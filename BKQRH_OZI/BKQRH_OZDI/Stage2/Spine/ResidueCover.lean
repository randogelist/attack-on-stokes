import BKQRH_OZDI.Stage2.Spine.TransportAudit
namespace BKQRH_OZDI.Stage2
open BKQ BKQ.RHRamanujan
def CX_RESIDUE_COVER (GR : Prop) (U : OZDI.ZeroFamily) : Prop :=
  GR → AllOddIrrational → 0 < OZDI.residue →
    ∃ L : U.Object, U.zero L ((1 / 2 : ℂ) + (OZDI.residue : ℂ))
theorem spectral_transport_of_residue_cover (GR : Prop) (U : OZDI.ZeroFamily)
    (hc : CX_RESIDUE_COVER GR U) : CX_SPECTRAL_TRANSPORT GR U := by
  intro hg ho hn
  have hp : 0 < OZDI.residue := by
    rw [residue_of_failure hn]
    norm_num
  obtain ⟨L, hz⟩ := hc hg ho hp
  refine ⟨L, (1 / 2 : ℂ) + (OZDI.residue : ℂ), hz, ?_⟩
  intro he
  simp [Complex.add_re, Complex.ofReal_re] at he
  linarith
theorem extension_of_residue_cover (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U) (hc : CX_RESIDUE_COVER GR U) :
    BKQRH_EXTENSION :=
  extension_of_transport GR U hg hu (spectral_transport_of_residue_cover GR U hc)
theorem residue_cover_of_extension (GR : Prop) (U : OZDI.ZeroFamily)
    (he : BKQRH_EXTENSION) : CX_RESIDUE_COVER GR U := by
  intro _ ho hp
  exact False.elim (failure_of_positive_residue hp (he ho))
theorem residue_cover_iff_extension (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U) :
    CX_RESIDUE_COVER GR U ↔ BKQRH_EXTENSION :=
  ⟨extension_of_residue_cover GR U hg hu, residue_cover_of_extension GR U⟩
end BKQRH_OZDI.Stage2
