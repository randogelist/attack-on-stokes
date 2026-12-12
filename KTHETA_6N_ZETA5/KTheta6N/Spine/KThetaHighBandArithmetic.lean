import KTheta6N.Spine.High
import KTheta6N.Spine.KThetaHighFinite

/-! Candidate finite arithmetic for the exact high-prime charge. No Lean
compiler or axiom audit has been run. These lemmas do not establish a
p-adic bound, pole congruences, or `HighCoefficients`. -/

open Finset

namespace KTheta.HighBandArithmetic

/-- The protected extra nodes in the first band have the inclusive count
`min n (8n-2p)`. -/
theorem first_protected_extra_count (n p : ℕ) :
    (Icc 1 (min n (8*n-2*p))).card = min n (8*n-2*p) := by
  rw [Nat.card_Icc]
  omega

/-- The first-band formula counts the actual protected indices, rather
than merely an interval with the proposed size. -/
theorem first_protected_filter_count (n p : ℕ) :
    ((Icc 1 n).filter fun c => c ≤ 8*n-2*p).card = min n (8*n-2*p) := by
  have heq : (Icc 1 n).filter (fun c => c ≤ 8*n-2*p) =
      Icc 1 (min n (8*n-2*p)) := by
    ext c
    simp only [mem_filter, mem_Icc, le_min_iff]
    tauto
  rw [heq]
  exact first_protected_extra_count n p

/-- The second band's additional protected interval includes its left
endpoint, which is responsible for the `+1` in the charge. -/
theorem second_protected_extra_count (n p : ℕ) (h : 4*n < p) :
    (Icc (2*p-8*n) n).card = 9*n+1-2*p := by
  rw [Nat.card_Icc]
  omega

/-- The second-band interval is precisely the protected-index filter. -/
theorem second_protected_filter_count (n p : ℕ) (h : 4*n < p) :
    ((Icc 1 n).filter fun c => 2*p-8*n ≤ c).card = 9*n+1-2*p := by
  have heq : (Icc 1 n).filter (fun c => 2*p-8*n ≤ c) =
      Icc (2*p-8*n) n := by
    ext c
    simp only [mem_filter, mem_Icc]
    omega
  rw [heq]
  exact second_protected_extra_count n p h

/-- The first frozen branch agrees exactly with the nonzero high-pole
budget, protected-pole gain, exceptional zero-class cost, and corner cost. -/
theorem first_band_raw_charge (n p : ℕ) (hp : p ≤ 4*n) :
    Normalization.Profile.highRaw n p =
      -7 * ((8*(n:ℤ) - (p:ℤ)) - 1) +
      5 * (2*(n:ℤ) + min (n:ℤ) (8*(n:ℤ) - 2*(p:ℤ))) -
      6 - Normalization.Profile.highCorner n p := by
  simp only [Normalization.Profile.highRaw, if_pos hp,
    Normalization.Profile.highPoleCount,
    Normalization.Profile.protectedHighPoleCount, Int.ofNat_eq_natCast]

/-- The first part of the second frozen branch has the exact endpoint +4. -/
theorem second_band_left_raw_charge (n p : ℕ)
    (h4 : 4*n < p) (h16 : 3*p ≤ 16*n) (h9 : 2*p ≤ 9*n) :
    Normalization.Profile.highRaw n p =
      4-3*(p:ℤ)-6*(n:ℤ)-Normalization.Profile.highCorner n p := by
  simp only [Normalization.Profile.highRaw, if_neg (not_le_of_gt h4),
    if_pos h16, if_pos h9, Int.ofNat_eq_natCast]

/-- The second part of the second frozen branch. -/
theorem second_band_right_raw_charge (n p : ℕ)
    (h4 : 4*n < p) (h16 : 3*p ≤ 16*n) (h9 : 9*n < 2*p) :
    Normalization.Profile.highRaw n p =
      7*(p:ℤ)-51*(n:ℤ)-1-Normalization.Profile.highCorner n p := by
  simp only [Normalization.Profile.highRaw, if_neg (not_le_of_gt h4),
    if_pos h16, if_neg (not_le_of_gt h9), Int.ofNat_eq_natCast]

/-- In the late collision band the direct high-node count is `8n-p`. -/
theorem third_band_raw_charge (n p : ℕ)
    (h16 : 16*n < 3*p) (h8 : p ≤ 8*n) :
    Normalization.Profile.highRaw n p =
      -1-7*(8*(n:ℤ)-(p:ℤ)) +
        5*min (n:ℤ) (8*(n:ℤ)-(p:ℤ)) := by
  have h4 : 4*n < p := by omega
  simp only [Normalization.Profile.highRaw, if_neg (not_le_of_gt h4),
    if_neg (not_le_of_gt h16), if_pos h8, Int.ofNat_eq_natCast]

/-- Beyond all retained poles there is no high raw charge. -/
theorem after_eight_raw_charge (n p : ℕ) (h : 8*n < p) :
    Normalization.Profile.highRaw n p = 0 :=
  Normalization.Profile.frozen_highRaw_after_eight n p h

end KTheta.HighBandArithmetic
