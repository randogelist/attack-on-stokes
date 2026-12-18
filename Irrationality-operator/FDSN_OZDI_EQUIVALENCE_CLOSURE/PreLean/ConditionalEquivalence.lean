import FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.Condition
import FDSN_OZDI_TRANSFER.PreLean.Spine.StructuralEquivalence

/-!
# Conditional FDSN ↔ PFA ↔ OZDI target

This module joins the generic faithful-specialization contract to
the already native-work-passed numerical receiver equivalence.

It does not prove the FDSN-to-PFA direction. That implication is
the remaining specialization-equivalence obligation.
-/

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

variable {ι : Type*}
variable (K : Type*) [Field K] [Algebra ℚ K]
variable (B : IntermediateField ℚ K)
variable (f : ι → K)
variable (x : ι → ℂ)

/-- Existing numerical receiver equivalence, imported from the
exact OZDI PreLean endpoint. -/
theorem numericalOZDI_iff_PFA :
    CX01OZDI.OZDI.Statement ↔ CX01OZDI.FunctionalAnnihilation :=
  FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation

/-- The missing left-hand biconditional: under the faithful
specialization condition, FDSN relative independence is equivalent
to P-functional annihilation. -/
def FDSN_iff_PFA_under_condition : Prop :=
  FDSN_OZDI_FAITHFUL_SPECIALIZATION K B f x →
    (FDSNEndpoint K B f ↔ CX01OZDI.FunctionalAnnihilation)

/-- Full requested chain, with the two adjacent equivalences
displayed explicitly. -/
def Conditional_FDSN_PFA_OZDI_Equivalence : Prop :=
  FDSN_iff_PFA_under_condition K B f x ∧
  (CX01OZDI.OZDI.Statement ↔ CX01OZDI.FunctionalAnnihilation)

/-- The single remaining theorem required to establish the full
conditional chain. The right-hand numerical equivalence is already
available independently; only FDSN ↔ PFA is open. -/
def FullConditionalEquivalenceObligation : Prop :=
  FDSN_OZDI_FAITHFUL_SPECIALIZATION K B f x →
    (FDSNEndpoint K B f ↔ CX01OZDI.FunctionalAnnihilation) ∧
    (CX01OZDI.FunctionalAnnihilation ↔ CX01OZDI.OZDI.Statement)

end FDSNOZDIFaithfulSpecialization
