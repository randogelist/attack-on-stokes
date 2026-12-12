import BKQRH_OZI.RHRamanujan.Spine.Satake

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan

/-- Endpoint RR10 in the canonical BKQR-to-Ramanujan orientation. -/
theorem bkqrh_iff_rh_and_rank_one_ramanujan
    (D : CanonicalBKQRData) :
    CX_BKQRH ↔ RHZeta ∧ RAM_BKQR D := by
  constructor
  · intro h
    have hs : RHZeta ∧ D.rho = 0 :=
      (bkqrh_iff_rh_and_rho_zero D).mp h
    exact ⟨hs.1, (ramanujan_iff_rho_zero D).mpr hs.2⟩
  · rintro ⟨hRH, hRam⟩
    apply (bkqrh_iff_rh_and_rho_zero D).mpr
    exact ⟨hRH, (ramanujan_iff_rho_zero D).mp hRam⟩

/-- GOLD capstone in the requested `(RH + Ramanujan) ↔ BKQRH` orientation. -/
theorem rh_and_rank_one_ramanujan_iff_bkqrh
    (D : CanonicalBKQRData) :
    (RHZeta ∧ RAM_BKQR D) ↔ CX_BKQRH :=
  (bkqrh_iff_rh_and_rank_one_ramanujan D).symm

end BKQ.RHRamanujan
