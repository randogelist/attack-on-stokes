import BKQRH_OZDI.Stage2.Spine.Obstruction
namespace BKQRH_OZDI.Stage2
open BKQ BKQ.RHRamanujan
-- GR is an explicit parameter until the classical GR adapter is supplied.
-- U is the existing OZDI receiver interface, not a new enlarged family.
def CX_SPECTRAL_TRANSPORT (GR : Prop) (U : OZDI.ZeroFamily) : Prop :=
  GR → AllOddIrrational → ¬ OZDI.Statement →
    ∃ L : U.Object, ∃ s : ℂ, U.zero L s ∧ s.re ≠ 1 / 2
theorem extension_of_transport (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U)
    (hc : CX_SPECTRAL_TRANSPORT GR U) :
    BKQRH_EXTENSION := by
  intro ho
  by_contra hn
  obtain ⟨L, s, hz, hne⟩ := hc hg ho hn
  exact hne (hu L s hz)
end BKQRH_OZDI.Stage2
