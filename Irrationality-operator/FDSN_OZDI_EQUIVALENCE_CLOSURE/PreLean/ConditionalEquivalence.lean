import FDSN_OZDI_EQUIVALENCE_CLOSURE.PreLean.Condition
import FDSN_OZDI_TRANSFER.PreLean.Spine.StructuralEquivalence

/-!
# Conditional FDSN ↔ PFA ↔ OZDI theorem

FDSP2's faithful germ realization supplies the arithmetic-to-germ
step. The numerical specialization remains an explicit CX.

The natural biconditional is for rational algebraic independence
of the selected FDSN germ family. The actual FDSN relative endpoint
over coefficientField implies this rational shadow by restrictScalars.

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

/-- The actual FDSN relative endpoint always implies its rational
germ shadow by restriction of scalars. -/
theorem fdsnEndpoint_implies_rationalGerm
    (hF : FDSNEndpoint K B f) :
    RationalGermEndpoint K B f :=
  AlgebraicIndependent.restrictScalars
    (FaithfulSMul.algebraMap_injective ℚ B) hF

/-- Main equivalence for the rational FDSN-OZDI specialization:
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

/-- Single-condition form of the full relative-endpoint
biconditional. The first conjunct is the additional relative
base-change CX; the second is numerical faithful specialization. -/
theorem fullRelativeFDSN_iff_PFA_OZDI_under_condition
    (hFull : FullRelativeEquivalenceCondition K B f x) :
    (FDSNEndpoint K B f ↔ CX01OZDI.FunctionalAnnihilation) ∧
    (CX01OZDI.FunctionalAnnihilation ↔ OZDI.Statement) :=
  fullRelativeFDSN_iff_PFA_OZDI K B f x hFull.1 hFull.2


/-- Single-condition form of the user's requested full equivalence:
the full FDSN_ARITHMETICS relative endpoint iff PFA iff numerical
OZDI, conditional on both relative-base-change and faithful
point-specialization. -/
theorem fullRelativeFDSN_iff_PFA_OZDI_under_condition
    (hCondition : FullFDSN_OZDI_EQUIVALENCE_CONDITION K B f x) :
    (FDSNEndpoint K B f ↔ CX01OZDI.FunctionalAnnihilation) ∧
    (CX01OZDI.FunctionalAnnihilation ↔ OZDI.Statement) :=
  fullRelativeFDSN_iff_PFA_OZDI K B f x hCondition.1 hCondition.2

end FDSNOZDIFaithfulSpecialization
