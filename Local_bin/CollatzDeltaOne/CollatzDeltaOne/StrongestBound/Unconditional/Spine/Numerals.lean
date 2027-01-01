import CollatzDeltaOne.StrongestBound.Unconditional.Spine.Defect

/-! All power comparisons reduce to closed inequalities of natural numbers. -/
namespace CollatzDeltaOne.StrongestBound.Unconditional
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

private theorem compare_fraction (p q r s : ℕ) (hq : 0 < q) (hs : 0 < s)
    (h : p * s < r * q) : (p : ℝ) / q < (r : ℝ) / s := by
  apply (div_lt_div_iff₀ (Nat.cast_pos.mpr hq : (0 : ℝ) < q)
    (Nat.cast_pos.mpr hs : (0 : ℝ) < s)).mpr
  exact_mod_cast h

theorem binary_lt_r5 :
    (1 : ℝ) / 2^48416 < (243322483044101087644460 : ℝ) / 10^14598 := by
  have h := compare_fraction 1 (2^48416) 243322483044101087644460 (10^14598)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h

theorem r5_lt_r7 :
    (243322483044101087644460 : ℝ) / 10^14598 < (3 : ℝ) / 2^38053 := by
  have h := compare_fraction 243322483044101087644460 (10^14598) 3 (2^38053)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

theorem r7_floor (h : IntervalBound (2^38053)) {δ : ℝ} (hd : HasDensity δ) :
    (3 : ℝ) / 2^38053 ≤ δ := by
  have hl := density_floor (K := 2^38053) (by decide +kernel) h hd
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hl

theorem transfer (h : IntervalBound (2^38053)) {δ : ℝ} (hd : HasDensity δ) :
    (3 : ℝ) / 2^38053 ≤ δ ∧
    (243322483044101087644460 : ℝ) / 10^14598 < δ ∧
    (1 : ℝ) / 2^48416 < δ := by
  have h₁ := r7_floor h hd
  have h₂ := r5_lt_r7.trans_le h₁
  exact ⟨h₁, h₂, binary_lt_r5.trans h₂⟩

theorem cutoffs_of_interval (h : IntervalBound (2^38053)) (n : ℕ) (hn : 1 ≤ n) :
    3 * (n+1) ≤ 2^38053 * count n ∧
    3 * (2*n+1) ≤ 2 * (2^38053 * apCount 3 2 n) :=
  ⟨finite_all (K := 2^38053) (by decide +kernel) h n hn,
   finite_monks (K := 2^38053) (by decide +kernel) h n hn⟩

end CollatzDeltaOne.StrongestBound.Unconditional
