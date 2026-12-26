import Spine.HalfScreen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A uniform slope bound for the positive part of the centered squared
series above any threshold. -/

namespace SteklovOdd

noncomputable def excessSlope (v : ℕ → ℝ) (N : ℕ) (d : ℝ) : ℝ :=
  2 * (halfEnvelope v N + |d|) *
    (∑ i ∈ Finset.range N, |v i| * ((i + 1 : ℕ) : ℝ))

theorem excessSlope_nonneg (v : ℕ → ℝ) (N : ℕ) (d : ℝ) : 0 ≤ excessSlope v N d := by
  unfold excessSlope halfEnvelope
  exact mul_nonneg (mul_nonneg zero_le_two
    (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))

private theorem halfSeries_change (v : ℕ → ℝ) (N : ℕ) (x y : ℝ) :
    |halfSeries v N x - halfSeries v N y| ≤
      (∑ i ∈ Finset.range N, |v i| * ((i + 1 : ℕ) : ℝ)) * |x - y| := by
  unfold halfSeries
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  let n : ℝ := ((i + 1 : ℕ) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  rw [← mul_sub, abs_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (Real.abs_cos_sub_cos_le (n * x) (n * y)).trans_eq
    (by rw [← mul_sub, abs_mul, abs_of_nonneg hn])

private theorem halfSeries_sq_change (v : ℕ → ℝ) (N : ℕ) (d x y : ℝ) :
    |(halfSeries v N x - d) ^ 2 - (halfSeries v N y - d) ^ 2| ≤
      excessSlope v N d * |x - y| := by
  have hc (z : ℝ) : |halfSeries v N z - d| ≤ halfEnvelope v N + |d| := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add (halfSeries_bound v N z) (abs_neg d).le)
  have hs : |(halfSeries v N x - d) + (halfSeries v N y - d)| ≤
      2 * (halfEnvelope v N + |d|) := by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hc x) (hc y))
  have he : (halfSeries v N x - d) ^ 2 - (halfSeries v N y - d) ^ 2 =
      ((halfSeries v N x - d) + (halfSeries v N y - d)) *
        (halfSeries v N x - halfSeries v N y) := by ring
  rw [he, abs_mul, excessSlope, mul_assoc]
  exact mul_le_mul hs (halfSeries_change v N x y) (abs_nonneg _) ((abs_nonneg _).trans hs)

theorem excessSlope_bound (v : ℕ → ℝ) (N : ℕ) (d q x y : ℝ) :
    max ((halfSeries v N x - d) ^ 2 - q) 0 ≤
      max ((halfSeries v N y - d) ^ 2 - q) 0 + excessSlope v N d * |x - y| := by
  apply max_le
  · have h := (le_abs_self _).trans (halfSeries_sq_change v N d x y)
    linarith only [h, le_max_left ((halfSeries v N y - d) ^ 2 - q) 0]
  · exact add_nonneg (le_max_right _ _) (mul_nonneg (excessSlope_nonneg v N d) (abs_nonneg _))

end SteklovOdd
