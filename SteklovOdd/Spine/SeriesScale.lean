import Spine.CenterScale

/-! Thresholds scale quadratically when the trace and its center
are rescaled by the same real number. -/

namespace SteklovOdd

theorem excessCost_scale (f : ℝ → ℝ) (t d q a : ℝ) :
    excessCost (fun x => a * f x) t (a*d) (a^2*q) = a^2 * excessCost f t d q := by
  have he (x : ℝ) : max ((a * f x - a*d)^2 - a^2*q) 0 =
      a^2 * max ((f x - d)^2-q) 0 := by
    rw [← mul_sub, mul_pow, ← mul_sub]
    rcases le_total 0 ((f x - d)^2-q) with h | h
    · rw [max_eq_left h, max_eq_left (mul_nonneg (sq_nonneg _) h)]
    rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h), mul_zero]
  simp only [excessCost, he, intervalIntegral.integral_const_mul]
  ring

theorem series_excess_scale (v : ℕ → ℝ) (N : ℕ) {t d q : ℝ} (a : ℝ) (hq : 0 ≤ q)
    (he : excessCost (halfSeries v N) t d q ≤ oddCosRecip t * halfCost v N) :
    ∃ c r : ℝ, 0 ≤ r ∧ excessCost (halfSeries (fun i => a * v i) N) t c r ≤
      oddCosRecip t * halfCost (fun i => a * v i) N := by
  refine ⟨a*d, a^2*q, mul_nonneg (sq_nonneg _) hq, ?_⟩
  rw [halfSeries_scale, excessCost_scale, halfCost_scale, mul_left_comm (oddCosRecip t)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end SteklovOdd
