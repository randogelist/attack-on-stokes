import FDSN_OZDI_TRANSFER.PreLean.Spine.PrimePowerMoments

/-!
# Cofinal QQRH prime-power admission into the P-functional

The arithmetic branch is split into two obligations:

1. CofinalQQRHPrimePowerControl: derive vanishing of the prime-indexed
   P-gradient coefficients from RH, cofinal QQRH scales and finite AX.
2. PrimeCoefficientSeparation: prove that a finite-support Dirichlet
   gradient whose coefficients vanish at every prime has zero evaluated
   gradient.

The second is a finite-support arithmetic separation lemma, independent
of RH. Once the gradient is zero, every coefficient and hence the complete
P-functional vanish. The passed PFA/OZDI receiver then gives OZDI.

Neither open obligation is installed as an axiom.
-/ 

noncomputable section

namespace FDSNOZDITransfer.PreLean.PrimePowerAdmission

open FDSNOZDITransfer.PreLean
open FDSNOZDITransfer.PreLean.SelectedAX
open CX01OZDI

/-- The arithmetic output of the cofinal QQRH moment branch is
factored through the principal prime-power moment family. -/
/-- Finite-support prime separation: vanishing of the P-gradient
Dirichlet coefficients at every prime forces the evaluated gradient to
vanish. The intended proof selects the least exponent k and, within that
fiber, the greatest logarithmic degree r, then lets primes tend to infinity. -/
def PrimeCoefficientSeparation : Prop :=
  ∀ p : Poly, Relation p →
    (∀ q : ℕ, q.Prime → coefficient p (q - 1) = 0) →
    ∀ i : Index, gradient p i = 0

/-- Zero evaluated gradient makes every natural-index coefficient zero. -/
theorem coefficient_zero_of_gradient_zero
    (p : Poly) (hgrad : ∀ i : Index, gradient p i = 0) (n : ℕ) :
    coefficient p n = 0 := by
  unfold coefficient
  apply Finset.sum_eq_zero
  intro i hi
  simp [hgrad i]

/-- Zero evaluated gradient annihilates the complete P-functional. -/
theorem pfunctional_zero_of_gradient_zero
    (p : Poly) (hgrad : ∀ i : Index, gradient p i = 0) (z : ℂ) :
    PFunctional p z = 0 := by
  unfold PFunctional
  have hc : ∀ n : ℕ, coefficient p n = 0 :=
    coefficient_zero_of_gradient_zero p hgrad
  simp [hc]

/-- Cofinal prime-power control plus finite-support prime separation
gives P-functional annihilation for every numerical polynomial relation. -/
theorem pfa_of_cofinal_prime_power_control
    (hRH : ClassicalRH)
    (hCofinal : CofinalQQRH)
    (M : PrincipalMomentFamily)
    (hCofinalMoment : CofinalQQRHToMomentAnnihilation M)
    (hMomentRecovery : MomentAnnihilationToPrimeCoefficients M)
    (hPrimeSeparation : PrimeCoefficientSeparation) :
    FunctionalAnnihilation := by
  intro p hp z
  have hPrimeControl :=
    cofinalQQRH_primePowerControl_of_moment_bridges
      M hCofinalMoment hMomentRecovery
  exact pfunctional_zero_of_gradient_zero p
    (hPrimeSeparation p hp
      (hPrimeControl hRH hCofinal finiteArithmeticAX_available p hp))
    z

/-- Requested OZDI result, routed through the existing P-functional
annihilation equivalence. -/
theorem ozdi_of_rh_cofinal_qqrh
    (hRH : ClassicalRH)
    (hCofinal : CofinalQQRH)
    (M : PrincipalMomentFamily)
    (hCofinalMoment : CofinalQQRHToMomentAnnihilation M)
    (hMomentRecovery : MomentAnnihilationToPrimeCoefficients M)
    (hPrimeSeparation : PrimeCoefficientSeparation) :
    _root_.OZDI.Statement :=
  (ozdi_iff_functionalAnnihilation).2
    (pfa_of_cofinal_prime_power_control
      hRH hCofinal M hCofinalMoment hMomentRecovery hPrimeSeparation)

/-- Convenience capstone using the two explicitly registered CX inputs. -/
theorem ozdi_of_selected_prime_power_inputs
    (M : PrincipalMomentFamily)
    (hCofinalMoment : CofinalQQRHToMomentAnnihilation M)
    (hMomentRecovery : MomentAnnihilationToPrimeCoefficients M)
    (hPrimeSeparation : PrimeCoefficientSeparation) :
    _root_.OZDI.Statement :=
  ozdi_of_rh_cofinal_qqrh
    cx_classicalRH cx_cofinal_qqrh M hCofinalMoment
    hMomentRecovery hPrimeSeparation

#check CofinalQQRHToMomentAnnihilation
#check MomentAnnihilationToPrimeCoefficients
#check PrimeCoefficientSeparation
#check coefficient_zero_of_gradient_zero
#check pfunctional_zero_of_gradient_zero
#check pfa_of_cofinal_prime_power_control
#check ozdi_of_rh_cofinal_qqrh
#check ozdi_of_selected_prime_power_inputs

#print axioms pfa_of_cofinal_prime_power_control
#print axioms ozdi_of_rh_cofinal_qqrh
#print axioms ozdi_of_selected_prime_power_inputs

end FDSNOZDITransfer.PreLean.PrimePowerAdmission
