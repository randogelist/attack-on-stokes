import BKQRH_OZI.RHRamanujan.Spine.Residue

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan

/-- Endpoint RR08/09a: the positive rank-one parameter has unit modulus
exactly when the exceptional residue vanishes. -/
theorem abs_satakeParameter_eq_one_iff (D : CanonicalBKQRData) :
    |satakeParameter D| = 1 ↔ D.rho = 0 := by
  have hnonneg : 0 ≤ satakeParameter D :=
    (satakeParameter_pos D).le
  rw [abs_of_nonneg hnonneg]
  constructor
  · intro h
    dsimp [satakeParameter] at h
    linarith
  · intro h
    simp [satakeParameter, h]

/-- Endpoint RR09: BKQR rank-one Ramanujan is exactly residue zero. -/
theorem ramanujan_iff_rho_zero (D : CanonicalBKQRData) :
    RAM_BKQR D ↔ D.rho = 0 := by
  simpa [RAM_BKQR, RankOneSatakeRamanujan, bkqrSatakeDatum] using
    abs_satakeParameter_eq_one_iff D

/-- The arithmetic interpretation of the canonical rank-one condition. -/
theorem ramanujan_iff_ozi (D : CanonicalBKQRData) :
    RAM_BKQR D ↔ OZI :=
  (ramanujan_iff_rho_zero D).trans (rho_zero_iff_ozi D)

end BKQ.RHRamanujan
