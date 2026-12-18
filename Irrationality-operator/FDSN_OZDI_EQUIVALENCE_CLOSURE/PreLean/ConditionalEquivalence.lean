import FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.Condition
import FDSN_OZDI_TRANSFER.PreLean.Spine.StructuralEquivalence

/-!
# Conditional FDSN ↔ PFA ↔ OZDI theorem

The natural left endpoint is rational algebraic independence of
the selected FDSN germ family. The actual FDSN relative endpoint
over coefficientField implies this rational shadow by restrictScalars.

The numerical specialization CX then identifies the rational germ
shadow with OZDI. The previously checked receiver identifies OZDI
with P-functional annihilation.

A biconditional for the stronger relative endpoint requires the
additional RelativeBaseChange condition.
-/

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

variable {ι : Type*}
variable (K : Type*) [Field K] [Algebra ℚ K]
variable (B : Type*) [Field B] [Algebra ℚ B] [Algebra B K]
  [IsScalarTower ℚ B K]
variable (f : ι → K)
variable (x : ι → ℂ)

/-- Existing numerical receiver equivalence, imported from the
exact previously native-work-passed OZDI source revision. -/
theorem numericalOZDI_iff_PFA :
    OZDI.Statement ↔ CX01OZDI.FunctionalAnnihilation :=
  FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation

/-- Under faithful numerical specialization, the rational FDSN
germ shadow is equivalent to P-functional annihilation. -/
theorem rationalFDSN_iff_PFA_under_CX
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    RationalGermEndpoint K B f ↔ CX01OZDI.FunctionalAnnihilation :=
  (rationalGerm_iff_OZDI K B f x hCX).trans numericalOZDI_iff_PFA

/-- The actual relative FDSN endpoint always implies its rational
germ shadow by restriction of scalars. -/
theorem fdsnEndpoint_implies_rationalGerm
    (hF : FDSNEndpoint K B f) :
    RationalGermEndpoint K B f :=
  AlgebraicIndependent.restrictScalars
    (FaithfulSMul.algebraMap_injective ℚ B) hF

/-- The requested chain for the rational FDSN-OZDI specialization:
under CONDITION, rational germ independence iff PFA iff OZDI. -/
theorem conditional_FDSN_PFA_OZDI_equivalence
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    (RationalGermEndpoint K B f ↔ CX01OZDI.FunctionalAnnihilation) ∧
    (CX01OZDI.FunctionalAnnihilation ↔ OZDI.Statement) := by
  constructor
  · exact rationalFDSN_iff_PFA_under_CX K B f x hCX
  · exact numericalOZDI_iff_PFA.symm

/-- The full FDSN theorem is a sufficient provider for the
conditional PFA/OZDI endpoint. -/
theorem fdsnEndpoint_implies_PFA_and_OZDI
    (hF : FDSNEndpoint K B f)
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    CX01OZDI.FunctionalAnnihilation ∧ OZDI.Statement := by
  have hQ := fdsnEndpoint_implies_rationalGerm K B f hF
  have hO := (rationalGerm_iff_OZDI K B f x hCX).1 hQ
  exact ⟨(numericalOZDI_iff_PFA).2 hO, hO⟩

/-- The stronger relative FDSN endpoint is equivalent to PFA and
OZDI only under the additional relative-base-change condition. -/
theorem fullRelativeFDSN_iff_PFA_OZDI
    (hBase : RelativeBaseChange K B f)
    (hCX : FDSN_OZDI_FAITHFUL_SPECIALIZATION K f x) :
    (FDSNEndpoint K B f ↔ CX01OZDI.FunctionalAnnihilation) ∧
    (CX01OZDI.FunctionalAnnihilation ↔ OZDI.Statement) := by
  constructor
  · exact (fdsnEndpoint_iff_OZDI K B f x hBase hCX).trans
      numericalOZDI_iff_PFA
  · exact numericalOZDI_iff_PFA.symm

end FDSNOZDIFaithfulSpecialization
