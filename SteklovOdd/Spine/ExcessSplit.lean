import Spine.HalfScreen

/-! A weighted square estimate combines two excess bounds with
independently chosen centers and thresholds. -/

namespace SteklovOdd

open MeasureTheory

private theorem split_square_le (x y : ℝ) {s : ℝ} (hs : 0 < s) :
    (x + y) ^ 2 ≤ (1 + s) * x ^ 2 + (1 + 1 / s) * y ^ 2 := by
  have he : s * (1 + 1 / s) = s + 1 := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hs.ne']
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add s, ← mul_assoc s (1 + 1 / s), he]
  linarith only [sq_nonneg (s * x - y)]

private theorem split_excess_pointwise (x y d e q r : ℝ) {s : ℝ} (hs : 0 < s) :
    max ((x + y - (d + e)) ^ 2 - ((1 + s) * q + (1 + 1 / s) * r)) 0 ≤
      (1 + s) * max ((x - d) ^ 2 - q) 0 + (1 + 1 / s) * max ((y - e) ^ 2 - r) 0 := by
  have ha := (add_pos one_pos hs).le
  have hb := (add_pos one_pos (one_div_pos.mpr hs)).le
  apply max_le
  · rw [show x + y - (d + e) = (x - d) + (y - e) by ring]
    refine (sub_le_sub (split_square_le (x - d) (y - e) hs) le_rfl).trans ?_
    calc
      _ = (1 + s) * ((x - d) ^ 2 - q) + (1 + 1 / s) * ((y - e) ^ 2 - r) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ 0) hb)
  · exact add_nonneg (mul_nonneg ha (le_max_right _ 0)) (mul_nonneg hb (le_max_right _ 0))

theorem excessCost_add_le_pair {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (t d e q r : ℝ) {s : ℝ} (hs : 0 < s) :
    excessCost (fun x => f x + g x) t (d + e) ((1 + s) * q + (1 + 1 / s) * r) ≤
      (1 + s) * excessCost f t d q + (1 + 1 / s) * excessCost g t e r := by
  let F (x : ℝ) := max ((f x - d) ^ 2 - q) 0
  let G (x : ℝ) := max ((g x - e) ^ 2 - r) 0
  let H (x : ℝ) := max ((f x + g x - (d + e)) ^ 2 - ((1 + s) * q + (1 + 1 / s) * r)) 0
  have hF : Continuous F :=
    (((hf.sub continuous_const).pow 2).sub continuous_const).max continuous_const
  have hG : Continuous G :=
    (((hg.sub continuous_const).pow 2).sub continuous_const).max continuous_const
  have hH : Continuous H :=
    ((((hf.add hg).sub continuous_const).pow 2).sub continuous_const).max continuous_const
  have hi := (hF.intervalIntegrable 0 Real.pi (μ := volume)).const_mul (1 + s)
  have hj := (hG.intervalIntegrable 0 Real.pi (μ := volume)).const_mul (1 + 1 / s)
  have he : (∫ x in (0 : ℝ)..Real.pi, H x) ≤
      (1 + s) * (∫ x in (0 : ℝ)..Real.pi, F x) +
      (1 + 1 / s) * (∫ x in (0 : ℝ)..Real.pi, G x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi hj]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (hH.intervalIntegrable _ _) (hi.add hj) ?_
    intro x _
    exact split_excess_pointwise (f x) (g x) d e q r hs
  unfold H F G at he
  unfold excessCost
  linarith only [he]

theorem excessCost_add_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (t d q : ℝ) {s : ℝ} (hs : 0 < s) :
    excessCost (fun x => f x + g x) t d ((1 + s) * q) ≤
      (1 + s) * excessCost f t d q + (1 + 1 / s) * (∫ x in (0 : ℝ)..Real.pi, g x ^ 2) := by
  have he : excessCost g t 0 0 = ∫ x in (0 : ℝ)..Real.pi, g x ^ 2 := by
    simp only [excessCost, sub_zero, max_eq_left (sq_nonneg _), zero_mul, zero_add]
  simpa only [he, mul_zero, add_zero] using excessCost_add_le_pair hf hg t d 0 q 0 hs

end SteklovOdd
