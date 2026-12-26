import Spine.HalfExcess

/-! Two elementary thresholds discard coefficient vectors whose full
mass or uniform bound already fits the desired energy budget. -/

namespace SteklovOdd

open Set

noncomputable def halfEnvelope (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, |v i|

noncomputable def halfNormSq (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.pi / 2 * ∑ i ∈ Finset.range N, (v i)^2

theorem halfSeries_bound (v : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    |halfSeries v N x| ≤ halfEnvelope v N := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem excess_zero (v : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    excessCost (halfSeries v N) t 0 0 = halfNormSq v N := by
  simp only [excessCost, sub_zero, max_eq_left (sq_nonneg _), zero_mul, zero_add]
  exact halfSeries_sq v N

theorem excess_envelope (v : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    excessCost (halfSeries v N) t 0 (halfEnvelope v N ^ 2) =
      halfEnvelope v N ^ 2 * (Real.pi * t) := by
  have he (x : ℝ) : max ((halfSeries v N x - 0)^2 - halfEnvelope v N ^ 2) 0 = 0 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (halfSeries_bound v N x) 2
    rw [sq_abs] at h
    rw [sub_zero, max_eq_right (sub_nonpos.mpr h)]
  simp only [excessCost, he, intervalIntegral.integral_zero, add_zero]

end SteklovOdd
