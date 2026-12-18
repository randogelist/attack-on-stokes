import FDSN_OZDI_TRANSFER.PreLean.AX_main

/-!
# Cofinal QQRH prime-power admission into the P-functional

The arithmetic branch is made explicit at prime indices. It is not
collapsed into an opaque RH/cofinal-QQRH -> PFA hypothesis.

Two separate obligations remain:

1. CofinalQQRHPrimePowerControl: derive vanishing of the prime-indexed
   P-gradient coefficients from RH, the cofinal QQRH scales and finite AX.
2. PrimeToPFunctionalRigidity: propagate prime-indexed coefficient
   vanishing to annihilation of the full P-functional.

The second is the analytic/arithmetic completion step. It is deliberately
not asserted as a theorem or axiom here.

Once both are supplied, PFA follows directly, and the already passed
PFA <-> OZDI receiver gives the requested capstone.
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

/-- Analytic/arithmetic propagation from prime-indexed coefficients to
the complete P-functional. This is the remaining P-functional bridge. -/
def PrimeToPFunctionalRigidity : Prop :=
  ∀ p : Poly, Relation p →
    (∀ q : ℕ, q.Prime → coefficient p (q - 1) = 0) →
    ∀ z : ℂ, PFunctional p z = 0

/-- The two explicit bridges yield P-functional annihilation. -/
theorem pfa_of_cofinal_prime_power_control
    (hRH : ClassicalRH)
    (hCofinal : CofinalQQRH)
    (hPrimeControl : CofinalQQRHPrimePowerControl)
    (hPrimeRigidity : PrimeToPFunctionalRigidity) :
    FunctionalAnnihilation := by
  intro p hp z
  apply hPrimeRigidity p hp
  exact hPrimeControl hRH hCofinal finiteArithmeticAX_available p hp

/-- Requested OZDI result, routed through the existing P-functional
annihilation equivalence. -/
theorem ozdi_of_rh_cofinal_qqrh
    (hRH : ClassicalRH)
    (hCofinal : CofinalQQRH)
    (hPrimeControl : CofinalQQRHPrimePowerControl)
    (hPrimeRigidity : PrimeToPFunctionalRigidity) :
    _root_.OZDI.Statement :=
  (ozdi_iff_functionalAnnihilation).2
    (pfa_of_cofinal_prime_power_control
      hRH hCofinal hPrimeControl hPrimeRigidity)

/-- Convenience capstone using the two explicitly registered CX inputs. -/
theorem ozdi_of_selected_prime_power_inputs
    (hPrimeControl : CofinalQQRHPrimePowerControl)
    (hPrimeRigidity : PrimeToPFunctionalRigidity) :
    _root_.OZDI.Statement :=
  ozdi_of_rh_cofinal_qqrh
    cx_classicalRH cx_cofinal_qqrh hPrimeControl hPrimeRigidity

#check CofinalQQRHPrimePowerControl
#check PrimeToPFunctionalRigidity
#check pfa_of_cofinal_prime_power_control
#check ozdi_of_rh_cofinal_qqrh
#check ozdi_of_selected_prime_power_inputs

#print axioms pfa_of_cofinal_prime_power_control
#print axioms ozdi_of_rh_cofinal_qqrh
#print axioms ozdi_of_selected_prime_power_inputs

end FDSNOZDITransfer.PreLean.PrimePowerAdmission
