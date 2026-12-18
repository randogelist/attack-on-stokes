import FDSN_OZDI_TRANSFER.PreLean.Spine.PrimePowerMoments
import FDSN_OZDI_PRIME_LIFT.PrimeLift

/-!
# Cofinal QQRH prime-power admission into the P-functional

The receiver is deliberately applied to a nonzero minimal relation.
For arbitrary polynomial relations, the evaluated gradient can vanish
(for example, a power of a minimal relation), so prime-row separation
must not be applied to every relation indiscriminately.

The correct contradiction route is:
1. assume OZDI fails;
2. extract a nonzero minimal relation with nonzero evaluated gradient;
3. use moment annihilation and Dirichlet coefficient recovery to make
   every prime predecessor coefficient vanish;
4. use prime-row linear independence to find a prime with nonzero
   gradient-row pairing;
5. identify that pairing with the same predecessor coefficient.

The result is OZDI, and the existing structural equivalence then yields
P-functional annihilation.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.PrimePowerAdmission

open FDSNOZDITransfer.PreLean
open FDSNOZDITransfer.PreLean.SelectedAX
open FDSNOZDITransfer.PreLean.PrimePowerMoments
open CX01OZDI
open FDSNOZDIPrimeLift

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

/-- Cofinal moment control and Dirichlet coefficient recovery force
every prime predecessor coefficient of a numerical relation to vanish. -/
theorem prime_coefficients_zero_of_cofinal_moment_control
    (hRH : ClassicalRH)
    (hCofinal : CofinalQQRH)
    (M : PrincipalMomentFamily)
    (hCofinalMoment : CofinalQQRHToMomentAnnihilation M)
    (hMomentRecovery : MomentAnnihilationToPrimeCoefficients M)
    (p : Poly) (hp : Relation p) :
    ∀ q : ℕ, q.Prime → coefficient p (q - 1) = 0 := by
  intro q hq
  apply hMomentRecovery p hp
  intro s
  exact hCofinalMoment hRH hCofinal finiteArithmeticAX_available p hp s

/-- The key receiver: classical RH/cofinal QQRH moment control and
prime-row independence rule out every nonzero minimal numerical relation.
The minimal-relation hypothesis is essential: arbitrary relation
polynomials need not have nonzero evaluated gradient. -/
theorem ozdi_of_cofinal_prime_power_control
    (hRH : ClassicalRH)
    (hCofinal : CofinalQQRH)
    (M : PrincipalMomentFamily)
    (hCofinalMoment : CofinalQQRHToMomentAnnihilation M)
    (hMomentRecovery : MomentAnnihilationToPrimeCoefficients M)
    (hRows : PrimeRowsIndependent) :
    _root_.OZDI.Statement := by
  by_contra hOZDI
  obtain ⟨p, hp0, hp, hgrad⟩ :=
    minimalRelationBridge_derived hOZDI
  have hPrimeCoefficients :=
    prime_coefficients_zero_of_cofinal_moment_control
      hRH hCofinal M hCofinalMoment hMomentRecovery p hp
  obtain ⟨q, hrow⟩ :=
    exists_prime_nonzero_gradient_row hRows p hgrad
  have hzero := hPrimeCoefficients q.val q.property
  have hrowCoefficient := coefficient_at_prime_predecessor p q
  exact hrow (hrowCoefficient.trans hzero)

/-- P-functional annihilation follows from the numerical OZDI receiver
through the already established structural equivalence. -/
theorem pfa_of_cofinal_prime_power_control
    (hRH : ClassicalRH)
    (hCofinal : CofinalQQRH)
    (M : PrincipalMomentFamily)
    (hCofinalMoment : CofinalQQRHToMomentAnnihilation M)
    (hMomentRecovery : MomentAnnihilationToPrimeCoefficients M)
    (hRows : PrimeRowsIndependent) :
    FunctionalAnnihilation :=
  (ozdi_iff_functionalAnnihilation).1
    (ozdi_of_cofinal_prime_power_control
      hRH hCofinal M hCofinalMoment hMomentRecovery hRows)

/-- Convenience capstone using the two explicitly registered arithmetic
CX inputs. -/
theorem ozdi_of_selected_prime_power_inputs
    (M : PrincipalMomentFamily)
    (hCofinalMoment : CofinalQQRHToMomentAnnihilation M)
    (hRows : PrimeRowsIndependent) :
    _root_.OZDI.Statement :=
  ozdi_of_cofinal_prime_power_control
    cx_classicalRH cx_cofinal_qqrh M hCofinalMoment
    (by
      intro p hp hMoment q hq
      exact hMoment q) hRows

#check prime_coefficients_zero_of_cofinal_moment_control
#check ozdi_of_cofinal_prime_power_control
#check pfa_of_cofinal_prime_power_control
#check ozdi_of_selected_prime_power_inputs

#print axioms prime_coefficients_zero_of_cofinal_moment_control
#print axioms ozdi_of_cofinal_prime_power_control
#print axioms pfa_of_cofinal_prime_power_control
#print axioms ozdi_of_selected_prime_power_inputs

end FDSNOZDITransfer.PreLean.PrimePowerAdmission
