import KTheta6N.Spine.P8HighCore

/-!
Candidate bridge from the frozen integer scaffold to the audited seven-strip
integer affine expression. This is an uncompiled A-tier candidate; the
identification with the real windowed profile is still separate.
-/

namespace KTheta.Phase9.High

open KTheta.Phase5.Profile
open KTheta.Phase4.Profile
open KTheta.Phase8.HighCore

/-- The natural-input raw ideal is the integer raw expression. -/
theorem rawIdeal_eq_raw (n p : ℕ) :
    rawIdeal n p = raw (n : ℤ) (p : ℤ) := by
  simp only [rawIdeal, raw, Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat]
  split_ifs <;> omega

/-- In the high range the first factorial quotient has three cases. -/
theorem scaffold_eq_affine (n p : ℕ) (hp : 3*n < p) (hp12 : p ≤ 12*n) :
    integerScaffold n p = affine (n : ℤ) (p : ℤ) := by
  have hp0 : 0 < p := by omega
  have hquot := KTheta.Phase6.Profile.quotient_below_four p (8*n) hp0 (by omega)
  unfold integerScaffold
  rw [rawIdeal_eq_raw]
  apply KTheta.Phase8.HighCore.affine_identity (n : ℤ) (p : ℤ)
    (((8*n)/p : ℕ) : ℤ) (by positivity) (by omega) (by omega)
  · intro h
    have h' : p ≤ 4*n := by omega
    have hq : (8*n)/p = 2 := by
      split_ifs at hquot <;> omega
    simp [hq]
  · intro h h8
    have h' : 4*n < p := by omega
    have h8' : p ≤ 8*n := by omega
    have hq : (8*n)/p = 1 := by
      split_ifs at hquot <;> omega
    simp [hq]
  · intro h
    have h' : 8*n < p := by omega
    have hq : (8*n)/p = 0 := by
      split_ifs at hquot <;> omega
    simp [hq]

end KTheta.Phase9.High
