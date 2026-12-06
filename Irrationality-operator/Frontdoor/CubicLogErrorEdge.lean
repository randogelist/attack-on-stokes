import Frontdoor.CountingEdge
import Frontdoor.GeometricGrowthEdge
import Frontdoor.ClippingCriterionEdge
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# FRONTDOOR: the logarithmic cubic denominator error is summable

The exact ratio polynomial gives `r / q^2 ∈ [1/2, 1]`. On that interval,
the elementary logarithm bound `|log t| ≤ 2 * (1 - t)` applies. Consequently
the actual error `log q_(n+1) - 3 log q_n` has absolute value at most `6/q_n`.
Geometric growth of the denominators supplies a summable majorant.

No error estimate or summability premise is assumed. The only restriction
is the admitted base `2 ≤ b`. Static candidate; native verification pending.
-/

namespace NumberTheory.Frontdoor

/-- The polynomial ratio identity also handles natural subtraction at zero. -/
theorem cubic_ratio_polynomial_cast (a : ℕ) :
    ((a * (a - 1) + 1 : ℕ) : ℝ) =
      ((a + 1 : ℕ) : ℝ)^2 - 3 * ((a + 1 : ℕ) : ℝ) + 3 := by
  cases a with
  | zero => norm_num
  | succ a =>
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring

theorem ratio_cast_polynomial (b n : ℕ) :
    (ratio b n : ℝ) = (denom b n : ℝ)^2 - 3 * (denom b n : ℝ) + 3 := by
  exact cubic_ratio_polynomial_cast (b ^ (3 ^ (n + 1)))

theorem ratio_div_denom_sq_bounds (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    (1 / 2 : ℝ) ≤ (ratio b n : ℝ) / (denom b n : ℝ)^2 ∧
      (ratio b n : ℝ) / (denom b n : ℝ)^2 ≤ 1 := by
  have hq : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
  have hq1 : (1 : ℝ) ≤ (denom b n : ℝ) := by
    exact_mod_cast (show 1 ≤ denom b n from denom_positive b n)
  have hsq : (denom b n : ℝ)^2 ≤ 2 * (ratio b n : ℝ) := by
    exact_mod_cast denom_sq_le_twice_ratio b hb n
  constructor
  · apply (le_div_iff₀ (pow_pos hq 2)).2
    linarith only [hsq]
  · apply (div_le_iff₀ (pow_pos hq 2)).2
    rw [ratio_cast_polynomial b n]
    linarith only [hq1]

/-- A useful logarithm bound for both the cubic and digit-floor errors. -/
theorem abs_log_le_twice_one_sub_of_half_le (t : ℝ)
    (hlo : (1 / 2 : ℝ) ≤ t) (hhi : t ≤ 1) :
    |Real.log t| ≤ 2 * (1 - t) := by
  have ht : 0 < t := by linarith only [hlo]
  have hprod : 0 ≤ (1 - t) * (2 * t - 1) :=
    mul_nonneg (by linarith only [hhi]) (by linarith only [hlo])
  have hinv : t⁻¹ - 1 ≤ 2 * (1 - t) := by
    have heq : t⁻¹ - 1 = (1 - t) / t := by
      rw [sub_div, one_div, div_self (ne_of_gt ht)]
    rw [heq]
    apply (div_le_iff₀ ht).2
    nlinarith only [hprod]
  have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.le hhi
  rw [abs_of_nonpos hlog]
  linarith only [Real.one_sub_inv_le_log_of_pos ht, hinv]

theorem cubicLogError_eq_log_ratio_square (b n : ℕ) :
    cubicLogError b n =
      Real.log ((ratio b n : ℝ) / (denom b n : ℝ)^2) := by
  have hr : (0 : ℝ) < (ratio b n : ℝ) := by
    exact_mod_cast ratio_positive b n
  have hq : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
  unfold cubicLogError
  rw [denom_log_step b n,
    Real.log_div (ne_of_gt hr) (pow_ne_zero 2 (ne_of_gt hq)), Real.log_pow]
  norm_num
  <;> ring

theorem one_sub_ratio_div_denom_sq_le (b n : ℕ) :
    1 - (ratio b n : ℝ) / (denom b n : ℝ)^2 ≤
      3 / (denom b n : ℝ) := by
  have hq : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
  calc
    1 - (ratio b n : ℝ) / (denom b n : ℝ)^2 =
        (3 * (denom b n : ℝ) - 3) / (denom b n : ℝ)^2 := by
      rw [ratio_cast_polynomial b n]
      field_simp [ne_of_gt hq]
      <;> ring
    _ ≤ (3 * (denom b n : ℝ)) / (denom b n : ℝ)^2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 3 / (denom b n : ℝ) := by
      field_simp [ne_of_gt hq]
      <;> ring

/-- A concrete summable majorant, valid from the first index. -/
theorem abs_cubicLogError_le (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    |cubicLogError b n| ≤ 6 / (denom b n : ℝ) := by
  have ht := ratio_div_denom_sq_bounds b hb n
  calc
    |cubicLogError b n| =
        |Real.log ((ratio b n : ℝ) / (denom b n : ℝ)^2)| := by
      rw [cubicLogError_eq_log_ratio_square]
    _ ≤ 2 * (1 - (ratio b n : ℝ) / (denom b n : ℝ)^2) :=
      abs_log_le_twice_one_sub_of_half_le _ ht.1 ht.2
    _ ≤ 2 * (3 / (denom b n : ℝ)) :=
      mul_le_mul_of_nonneg_left (one_sub_ratio_div_denom_sq_le b n) (by norm_num)
    _ = 6 / (denom b n : ℝ) := by ring

/-- The actual denominator contribution to the count normalization is
summable, with no remaining asymptotic assumption. -/
theorem summable_cubicLogError (b : ℕ) (hb : 2 ≤ b) :
    Summable (cubicLogError b) := by
  have hmajorant : Summable (fun n : ℕ ↦
      (6 : ℝ) * (denom b n : ℝ) ^ (-1 : ℝ)) :=
    (summable_denom_rpow_neg b hb 1 (by norm_num)).mul_left 6
  refine hmajorant.of_norm_bounded (fun n ↦ ?_)
  rw [Real.norm_eq_abs, Real.rpow_neg_one]
  simpa only [div_eq_mul_inv] using abs_cubicLogError_le b hb n

end NumberTheory.Frontdoor
