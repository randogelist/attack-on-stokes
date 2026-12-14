import BKQRH_OZI.RHRamanujan.Literature.Spine.Definitions
import BKQRH_OZI.RHRamanujan.OddZeta.Spine.Capstone

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan.Literature

universe u v w

/-- First arrow of the frozen chain, under the explicit CX_GR edge. -/
theorem grc_rh_implies_bkqrh
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQRData) (hGR : CX_GR A D) :
    CX_GRC A ∧ CX_RH → CX_BKQRH := by
  rintro ⟨hGRC, hRH⟩
  have hLink : CX_GRC A ↔ RAM_BKQR D := hGR
  exact (rh_and_rank_one_ramanujan_iff_bkqrh D).mp
    ⟨hRH, hLink.mp hGRC⟩

/-- Bidirectional version, using both directions of the frozen edge. -/
theorem grc_rh_iff_bkqrh
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQRData) (hGR : CX_GR A D) :
    (CX_GRC A ∧ CX_RH) ↔ CX_BKQRH := by
  constructor
  · exact grc_rh_implies_bkqrh A D hGR
  · intro hB
    have hLink : CX_GRC A ↔ RAM_BKQR D := hGR
    obtain ⟨hRH, hRam⟩ :=
      (bkqrh_iff_rh_and_rank_one_ramanujan D).mp hB
    exact ⟨hLink.mpr hRam, hRH⟩

/-- Direct arithmetic consequence: RH is unnecessary when CX_GR is
supplied. The canonical residue inputs remain explicit in D. -/
theorem grc_implies_all_odd
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQRData) (hGR : CX_GR A D) :
    CX_GRC A → AllOddIrrational := by
  intro hGRC
  have hLink : CX_GRC A ↔ RAM_BKQR D := hGR
  exact rho_zero_implies_all_odd D
    ((ramanujan_iff_rho_zero D).mp (hLink.mp hGRC))

/-- The arithmetic equivalence needs the additional canonical reverse
residue provider in CanonicalBKQROddData, exactly as in the old target. -/
theorem grc_iff_all_odd
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQROddData)
    (hGR : CX_GR A D.toCanonicalBKQRData) :
    CX_GRC A ↔ AllOddIrrational := by
  have hLink : CX_GRC A ↔ RAM_BKQR D.toCanonicalBKQRData := hGR
  exact hLink.trans (ramanujan_iff_all_odd D)

end BKQ.RHRamanujan.Literature
