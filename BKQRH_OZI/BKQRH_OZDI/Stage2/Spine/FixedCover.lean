import BKQRH_OZDI.Stage2.Spine.ResidueCover
namespace BKQRH_OZDI.Stage2
open BKQ BKQ.RHRamanujan
def CX_FIXED_COVER (GR : Prop) (U : OZDI.ZeroFamily) : Prop :=
  GR → AllOddIrrational → ¬ OZDI.Statement →
    ∃ L : U.Object, U.zero L (17 / 32 : ℂ)
theorem fixed_cover_iff_residue_cover (GR : Prop) (U : OZDI.ZeroFamily) :
    CX_FIXED_COVER GR U ↔ CX_RESIDUE_COVER GR U := by
  constructor
  · intro hc hg ho hp
    have hn := failure_of_positive_residue hp
    obtain ⟨L, hz⟩ := hc hg ho hn
    refine ⟨L, ?_⟩
    rw [residue_of_failure hn]
    convert hz using 1 <;> norm_num
  · intro hc hg ho hn
    have hp : 0 < OZDI.residue := by
      rw [residue_of_failure hn]
      norm_num
    obtain ⟨L, hz⟩ := hc hg ho hp
    rw [residue_of_failure hn] at hz
    refine ⟨L, ?_⟩
    convert hz using 1 <;> norm_num
theorem fixed_cover_stage2 (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U) (hc : CX_FIXED_COVER GR U) :
    BKQRH_EXTENSION :=
  extension_of_residue_cover GR U hg hu ((fixed_cover_iff_residue_cover GR U).mp hc)
end BKQRH_OZDI.Stage2
