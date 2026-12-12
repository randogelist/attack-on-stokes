import KTheta6N.Spine.P2Rates

/-!
Candidate arithmetic components for `HighProfileComparison 1`.

This module has not been compiled or audited. It does not assert the
high-profile comparison, the factorial-valuation identity, the finite
floor-count identity, or the connection to the seven-strip profile.
-/

namespace KTheta.Phase4.Profile

/-- The homogeneous high-pole expression before the small integer endpoint
corrections present in the frozen `highRaw` definition. -/
def rawIdeal (n p : ℕ) : ℤ :=
  if p ≤ 4*n then
    -7 * (8 * (n : ℤ) - (p : ℤ)) +
      5 * (2 * (n : ℤ) + min (n : ℤ) (8 * (n : ℤ) - 2 * (p : ℤ))) -
      max 0 (9 * (n : ℤ) - 2 * (p : ℤ))
  else if 3*p ≤ 16*n then
    if 2*p ≤ 9*n then
      -3 * (p : ℤ) - 6 * (n : ℤ) - max 0 (9 * (n : ℤ) - 2 * (p : ℤ))
    else
      7 * (p : ℤ) - 51 * (n : ℤ) - max 0 (9 * (n : ℤ) - 2 * (p : ℤ))
  else if p ≤ 8*n then
    -7 * (8 * (n : ℤ) - (p : ℤ)) +
      5 * min (n : ℤ) (8 * (n : ℤ) - (p : ℤ))
  else 0

/-- Freezing the integer endpoint corrections costs at most two. This is
independent of primality and does not bound the factorial contribution. -/
theorem highRaw_ge_rawIdeal_sub_two (n p : ℕ) :
    rawIdeal n p - 2 ≤ Normalization.Profile.highRaw n p := by
  simp only [rawIdeal, Normalization.Profile.highRaw,
    Normalization.Profile.highPoleCount,
    Normalization.Profile.protectedHighPoleCount,
    Normalization.Profile.highCorner, min_def, max_def,
    Int.ofNat_eq_natCast]
  split_ifs <;> omega

/-- Exact ceiling identity used for odd integer endpoints. -/
theorem odd_ceil_half (t : ℤ) (ht : t % 2 = 1) :
    2 * ((t + 1) / 2) = t + 1 := by
  omega

/-- Rounding an integer up to a half-integer loses at most one after
multiplying by two. -/
theorem ceil_half_error (t : ℤ) :
    0 ≤ 2 * ((t + 1) / 2) - t ∧ 2 * ((t + 1) / 2) - t ≤ 1 := by
  omega

/-- The clipping operation preserves the comparison between a number and
twice its rounded-down half, even for negative inputs. -/
theorem clipped_floor_half (t : ℤ) :
    2 * max 0 (t / 2) ≤ max 0 t := by
  simp only [max_def]
  split_ifs <;> omega

/-- A positive odd integer contributes a full unit of rounding gain. -/
theorem clipped_odd_gain (t : ℤ) (ht : 0 < t) (hodd : t % 2 = 1) :
    2 * max 0 (t / 2) + 1 = max 0 t := by
  simp only [max_def]
  split_ifs <;> omega

/-- The abstract rounding inequality in the paper proof. The link from
these integers to factorial valuations is a separate obligation. -/
theorem three_clipped_rounding_gain (base t1 t2 t3 : ℤ)
    (ht1 : 0 < t1) (hodd : t1 % 2 = 1) :
    base - (max 0 t1 + max 0 t2 + max 0 t3) + 1 ≤
      base - 2 * (max 0 (t1 / 2) + max 0 (t2 / 2) + max 0 (t3 / 2)) := by
  have h1 := clipped_odd_gain t1 ht1 hodd
  have h2 := clipped_floor_half t2
  have h3 := clipped_floor_half t3
  omega

end KTheta.Phase4.Profile
