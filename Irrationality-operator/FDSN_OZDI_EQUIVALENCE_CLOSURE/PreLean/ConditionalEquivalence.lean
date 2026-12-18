import FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.Condition
import FDSN_OZDI_TRANSFER.PreLean.Spine.StructuralEquivalence

/-!
# Conditional FDSN ↔ PFA ↔ OZDI theorem

The specialization condition is explicit:
- relative-to-rational coefficient-base transfer;
- polynomial relation reflection;
- exact numerical family/index identification.

Under these inputs, the FDSN relative endpoint is equivalent to
numerical OZDI. The existing native-work-passed OZDI receiver then
completes the chain to P-functional annihilation.

This file proves only the formal composition of those explicit
inputs. It does not prove that the CX specialization condition holds.
-/

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

variable {ι : Type*}
variable (K : Type*) [Field K] [Algebra ℚ K]
variable (B : Type*) [Field B] [Algebra ℚ B] [Algebra B K]
  [IsScalarTower ℚ B K]
variable (f : ι → K)
variable (x : ι → ℂ)

/-- The existing numerical receiver equivalence, imported from the
exact previously native-work-passed OZDI source revision. -/
theorem numericalOZDI_iff_PFA :
    OZDI.Statement ↔ CX01OZDI.FunctionalAnnihilation :=
  FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation

/-- Under faithful specialization, the FDSN relative endpoint is
equivalent to numerical OZDI. -/
theorem fdsnEndpoint_iff_OZDI_under_CX
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K B f x) :
    FDSNEndpoint K B f ↔ OZDI.Statement :=
  fdsnEndpoint_iff_OZDI K B f x hCX

/-- Main requested result: CONDITION implies the adjacent
biconditionals FDSN ↔ PFA and PFA ↔ OZDI. -/
theorem conditional_FDSN_PFA_OZDI_equivalence
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K B f x) :
    (FDSNEndpoint K B f ↔ CX01OZDI.FunctionalAnnihilation) ∧
    (CX01OZDI.FunctionalAnnihilation ↔ OZDI.Statement) := by
  constructor
  · exact (fdsnEndpoint_iff_OZDI_under_CX K B f x hCX).trans
      numericalOZDI_iff_PFA
  · exact numericalOZDI_iff_PFA.symm

/-- Compact chained form of the same conditional result. -/
theorem conditional_FDSN_iff_PFA_iff_OZDI
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K B f x) :
    FDSNEndpoint K B f ↔
      CX01OZDI.FunctionalAnnihilation ∧ OZDI.Statement := by
  constructor
  · intro hF
    have hPFA := (conditional_FDSN_PFA_OZDI_equivalence K B f x hCX).1.mp hF
    exact ⟨hPFA, (numericalOZDI_iff_PFA).mp hPFA⟩
  · rintro ⟨hPFA, _hOZDI⟩
    exact (conditional_FDSN_PFA_OZDI_equivalence K B f x hCX).1.mpr hPFA

end FDSNOZDIFaithfulSpecialization
