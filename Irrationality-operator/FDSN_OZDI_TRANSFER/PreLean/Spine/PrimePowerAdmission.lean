import FDSN_OZDI_TRANSFER.PreLean.AX_main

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

/-- Arithmetic output required from the cofinal angular-scale branch.
The index q-1 corresponds to the Dirichlet integer q. -/
def CofinalQQRHPrimePowerControl : Prop :=
  ∀ (hRH : ClassicalRH),
    CofinalQQRH →
    FiniteArithmeticAX →
    ∀ p : Poly, Relation p →
    ∀ q : ℕ, q.Prime →
      coefficient p (q - 1) = 0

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
    (hPrimeControl : CofinalQQRHPrimePowerControl)
    (hPrimeSeparation : PrimeCoefficientSeparation) :
    FunctionalAnnihilation := by
  intro p hp z
  apply pfunctional_zero_of_gradient_zero p
  exact hPrimeSeparation p hp
    (hPrimeControl hRH hCofinal finiteArithmeticAX_available p hp)
  exact z

/-- Requested OZDI result, routed through the existing P-functional
annihilation equivalence. -/
theorem ozdi_of_rh_cofinal_qqrh
    (hRH : ClassicalRH)
    (hCofinal : CofinalQQRH)
    (hPrimeControl : CofinalQQRHPrimePowerControl)
    (hPrimeSeparation : PrimeCoefficientSeparation) :
    _root_.OZDI.Statement :=
  (ozdi_iff_functionalAnnihilation).2
    (pfa_of_cofinal_prime_power_control
      hRH hCofinal hPrimeControl hPrimeSeparation)

/-- Convenience capstone using the two explicitly registered CX inputs. -/
theorem ozdi_of_selected_prime_power_inputs
    (hPrimeControl : CofinalQQRHPrimePowerControl)
    (hPrimeSeparation : PrimeCoefficientSeparation) :
    _root_.OZDI.Statement :=
  ozdi_of_rh_cofinal_qqrh
    cx_classicalRH cx_cofinal_qqrh hPrimeControl hPrimeSeparation

#check CofinalQQRHPrimePowerControl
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
