import FDSN_OZDI_TRANSFER.PreLean.Spine.StructuralEquivalence
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
RH interface for the prelean target.

The RH-to-annihilation provider is intentionally an explicit parameter.
No theorem deriving it from classical RH is currently available.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean

/-- Literal classical Riemann Hypothesis. -/
abbrev ClassicalRH : Prop := _root_.RiemannHypothesis

/-- The sole missing analytic transfer: classical RH implies
P-functional annihilation for every numerical polynomial relation. -/
def RHToPFA : Prop :=
  ClassicalRH → CX01OZDI.FunctionalAnnihilation

/-- Conditional OZDI consequence once the RH-to-PFA theorem is supplied. -/
theorem ozdi_of_rh_transfer
    (hTransfer : RHToPFA) :
    ClassicalRH → OZDI.Statement := by
  intro hRH
  exact
    (ozdi_iff_functionalAnnihilation).2
      (hTransfer hRH)

end FDSNOZDITransfer.PreLean
