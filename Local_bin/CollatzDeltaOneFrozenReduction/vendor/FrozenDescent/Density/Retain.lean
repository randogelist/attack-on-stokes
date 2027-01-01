/- Adapted from Level.Descent.Density.Retain by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import Level.Five.LateBandsWindow
public import Level.Five.ClockLate
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The late count window with lower starting precision and width at most 5000. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzPosDens.Level.FixedTime CollatzLocal.Five CollatzLocal.Five.LateBands

variable {n m : ℕ}

theorem log_threshold : Real.log 92000 ≤ 12 := by
  refine le_trans (Real.log_le_log (by norm_num) (show (92000 : ℝ) ≤ 2 ^ 17 by norm_num)) ?_
  rw [Real.log_pow]
  push_cast
  linarith only [Real.log_two_lt_d9]

theorem cube_bound {x : ℝ} (hx : 92000 ≤ x) : Real.log x ^ 3 ≤ 0.02 * x := by
  have hx0 : 0 < x := by linarith
  by_cases hsmall : Real.log x ≤ 12
  · refine (pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ x)) hsmall 3).trans ?_
    linarith
  have hh := Real.add_one_le_exp ((Real.log x - 12) / 3)
  have hp : Real.log x ≤ 12 * Real.exp ((Real.log x - 12) / 3) := by
    have := Real.exp_pos ((Real.log x - 12) / 3)
    linarith
  have hl := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ x)) hp 3
  have he : Real.exp 12 ≥ 92000 := (Real.log_le_iff_le_exp (by norm_num)).mp log_threshold
  rw [mul_pow, ← Real.exp_nat_mul, show (↑(3 : ℕ) : ℝ) * ((Real.log x - 12) / 3) =
    Real.log x - 12 by ring, Real.exp_sub, Real.exp_log hx0] at hl
  refine hl.trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left he hx0.le, hx0]

private theorem log_lower (hn : 92000 ≤ n) : 1 ≤ Real.log n := by
  have h := Real.log_le_log (by positivity) (show (2 : ℝ) ^ 2 ≤ n by
    exact_mod_cast (show 2 ^ 2 ≤ n by omega))
  rw [Real.log_pow] at h
  push_cast at h
  linarith only [h, Real.log_two_gt_d9]

theorem cut_radius (hn : 92000 ≤ n) : (radius n : ℝ) ≤ 0.0162 * n + 1 := by
  have h := late_log_bound (by norm_num) (show (92000 : ℝ) ≤ n by exact_mod_cast hn)
    (by norm_num) log_threshold
  have hs : (radius n : ℝ) < Real.sqrt (2 * n * Real.log n) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  refine hs.le.trans (add_le_add ?_ le_rfl)
  rw [Real.sqrt_le_left (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n), sq_nonneg (n : ℝ)]

theorem cut_gap (hn : 92000 ≤ n) (hw : n ≤ m + 5000) {d : ℕ} (hd : d ∈ counts n) :
    135 * n ≤ 1000 * (m + 1 - d) := by
  have hu := (mem_Icc.mp hd).2
  unfold winHi at hu
  have h : 2 * (d : ℝ) ≤ headLen n + 2 * (radius n : ℝ) := by
    exact_mod_cast (show 2 * d ≤ headLen n + 2 * radius n by omega)
  have hn' : (92000 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 100 * (d : ℝ) ≤ 81 * n := by
    linarith only [hn', h, (headLen_bounds n).2, cut_radius hn]
  have he' : 100 * d ≤ 81 * n := by exact_mod_cast he
  omega

private theorem radius_upper (n : ℕ) :
    (radius n : ℝ) < Real.sqrt (2 * n * Real.log n) + 1 :=
  Nat.ceil_lt_add_one (Real.sqrt_nonneg _)

theorem tiny_counts_card (hn : 92000 ≤ n) :
    ((counts n).card : ℝ) ≤ 3 * Real.sqrt ((n : ℝ) * Real.log n) := by
  have hc : (counts n).card ≤ 2 * radius n + 1 := by
    rw [counts, Nat.card_Icc, winLo, winHi]
    omega
  have hc' : ((counts n).card : ℝ) ≤ 2 * (radius n : ℝ) + 1 := by exact_mod_cast hc
  have hx : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)
  have hs : 30 ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
    apply Real.le_sqrt_of_sq_le
    exact le_trans (le_trans (by norm_num) (show (92000 : ℝ) ≤ n by exact_mod_cast hn))
      (le_mul_of_one_le_right (Nat.cast_nonneg n) (log_lower hn))
  have hw : Real.sqrt (2 * n * Real.log n) ≤ 1.45 * Real.sqrt ((n : ℝ) * Real.log n) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hx]
    linarith only [hx]
  linarith only [hc', radius_upper n, hw, hs]

/-- Failure of either the count test or the multiplier test. -/
theorem cut_loss (hn : 92000 ≤ n) :
    bmass (allWords (headLen n) \ kept n) ≤ 3 / (n : ℝ) ^ 2 := by
  have hn' : (92000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hl := Real.log_natCast_nonneg n
  have hH : (0 : ℝ) < headLen n := by linarith only [hn0, (headLen_bounds n).1]
  have hlen : (headLen n : ℝ) ≤ 2 * n := by linarith only [hn', (headLen_bounds n).2]
  have hr : 2 * (n : ℝ) * Real.log n ≤ (radius n : ℝ) ^ 2 := by
    have hc : Real.sqrt (2 * n * Real.log n) ≤ (radius n : ℝ) := Nat.le_ceil _
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
    rwa [Real.sq_sqrt (by positivity)] at hs
  have ht : -2 * (radius n : ℝ) ^ 2 / headLen n ≤ -(2 * Real.log n) := by
    rw [div_le_iff₀ hH]
    linarith only [hr, mul_le_mul_of_nonneg_right hlen hl]
  have he := Real.exp_le_exp.mpr ht
  rw [Real.exp_neg, show 2 * Real.log n = Real.log ((n : ℝ) ^ 2) by
    rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)] at he
  refine (goodHeads_omitted_le (by positivity : 0 < (n : ℝ) ^ 2)
    (Nat.cast_pos.mp hH) (radius n)).trans ?_
  rw [one_div, div_eq_mul_inv (3 : ℝ)]
  linarith only [he]

end CollatzLocal.Descent
end
