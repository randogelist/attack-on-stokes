import BKQRH_OZDI.Phase.Spine.Polynomial
namespace BKQRH_OZDI.Phase
open BKQ BKQ.RHRamanujan
def CX_PHASE_CANCELLATION (GR : Prop) (U : OZDI.ZeroFamily) : Prop :=
  GR → OZDI.URH U → AllOddIrrational → CX_PHASE_CERTIFICATE
theorem extension_of_phase (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U) (hc : CX_PHASE_CANCELLATION GR U) :
    BKQRH_EXTENSION := by
  intro ho
  exact statement_of_certificate (hc hg hu ho)
theorem residue_cover_of_phase (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U) (hc : CX_PHASE_CANCELLATION GR U) :
    Stage2.CX_RESIDUE_COVER GR U :=
  Stage2.residue_cover_of_extension GR U (extension_of_phase GR U hg hu hc)
theorem phase_stage (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U) (hc : CX_PHASE_CANCELLATION GR U) :
    BKQRH_EXTENSION ∧ (AllOddIrrational ↔ OZDI.Statement) := by
  have he := extension_of_phase GR U hg hu hc
  exact ⟨he, OZI_IFF_OZDI he⟩
end BKQRH_OZDI.Phase
#print axioms BKQRH_OZDI.Phase.finite_certificate
#print axioms BKQRH_OZDI.Phase.statement_of_certificate
#print axioms BKQRH_OZDI.Phase.residue_cover_of_phase
#print axioms BKQRH_OZDI.Phase.phase_stage
