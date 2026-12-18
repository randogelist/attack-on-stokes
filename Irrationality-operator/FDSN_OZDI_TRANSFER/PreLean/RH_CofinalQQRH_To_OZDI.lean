import FDSN_OZDI_TRANSFER.PreLean.AX_main

/-!
# RH + cofinal QQRH -> OZDI, through the passed P-functional receiver

This is the requested PreLean capstone.

Passed dependency:
  OZDI.Statement ↔ CX01OZDI.FunctionalAnnihilation

Explicit inputs:
  * classical RH;
  * cofinal QQRH slope existence;
  * selected finite arithmetic AX support (A39-A42, A46, A16).

The only open mathematical provider is the relation-sensitive arithmetic
closure from these inputs to P-functional annihilation. It is stated as a
named proposition, not introduced as an axiom and not filled with sorry.

No claim is made that RH and cofinal QQRH are logically independent:
the repository records their equivalence. The cofinal interface is retained
because the intended proof must extract a scale-dependent arithmetic
estimate from the selected unbounded slope sequence.
-/ 

noncomputable section

namespace FDSNOZDITransfer.PreLean.RHCoFinalOZDI

open FDSNOZDITransfer.PreLean
open FDSNOZDITransfer.PreLean.SelectedAX

/-- The sole remaining arithmetic bridge. Its conclusion is exactly the
already-defined P-functional annihilation endpoint. -/
def RHAndCofinalQQRHToPFA : Prop :=
  ∀ (hRH : ClassicalRH),
    CofinalQQRH →
    FiniteArithmeticAX →
    CX01OZDI.FunctionalAnnihilation

/-- The requested implication, conditional only on the explicit
relation-sensitive RH/cofinal-QQRH-to-PFA provider. -/
theorem ozdi_of_rh_and_cofinal_qqrh
    (hRH : ClassicalRH)
    (hCofinal : CofinalQQRH)
    (hTransfer : RHAndCofinalQQRHToPFA) :
    _root_.OZDI.Statement := by
  apply (ozdi_iff_functionalAnnihilation).2
  exact hTransfer hRH hCofinal finiteArithmeticAX_available

/-- The selected AX bundle supplies the two named hypotheses and finite
support without silently supplying the open PFA transfer. -/
theorem ozdi_of_selected_inputs
    (hTransfer : RHAndCofinalQQRHToPFA) :
    _root_.OZDI.Statement :=
  ozdi_of_rh_and_cofinal_qqrh
    cx_classicalRH
    cx_cofinal_qqrh
    hTransfer

/-- Explicit cofinal sequence used by the arithmetic-scale branch. -/
theorem selected_slope_sequence_spec (n : ℕ) :
    (n : ℝ) + 1 ≤ cofinalQQRHSlope n ∧
      QQRHAt (cofinalQQRHSlope n) :=
  cofinalQQRHSlope_spec n

#check ozdi_iff_functionalAnnihilation
#check finiteArithmeticAX_available
#check cofinalQQRHSlope_spec
#check RHAndCofinalQQRHToPFA
#check ozdi_of_rh_and_cofinal_qqrh
#check ozdi_of_selected_inputs

#print axioms finiteArithmeticAX_available
#print axioms selected_slope_sequence_spec
#print axioms ozdi_of_rh_and_cofinal_qqrh
#print axioms ozdi_of_selected_inputs

end FDSNOZDITransfer.PreLean.RHCoFinalOZDI
