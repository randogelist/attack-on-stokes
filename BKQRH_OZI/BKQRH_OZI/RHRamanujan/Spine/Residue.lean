import BKQRH_OZI.RHRamanujan.Spine.Definitions

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan

/-- Endpoint RR02: the canonical exceptional residue vanishes exactly at OZI. -/
theorem rho_zero_iff_ozi (D : CanonicalBKQRData) :
    D.rho = 0 ↔ OZI :=
  D.ozi_iff_rho_zero.symm

/-- Endpoint RR04: the canonical BKQR split in residue normal form. -/
theorem bkqrh_iff_rh_and_rho_zero (D : CanonicalBKQRData) :
    CX_BKQRH ↔ RHZeta ∧ D.rho = 0 := by
  constructor
  · intro h
    have hs : RHZeta ∧ OZI := D.bkqrh_iff_rh_and_ozi.mp h
    exact ⟨hs.1, D.ozi_iff_rho_zero.mp hs.2⟩
  · rintro ⟨hRH, hrho⟩
    apply D.bkqrh_iff_rh_and_ozi.mpr
    exact ⟨hRH, D.ozi_iff_rho_zero.mpr hrho⟩

end BKQ.RHRamanujan
