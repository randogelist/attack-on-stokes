import Spine.HalfRational

/-! Scaling all coefficients scales the weighted mean linearly and
both the centered mass and the energy quadratically. -/

namespace SteklovOdd

theorem halfSeries_scale (v : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    halfSeries (fun i => c * v i) N = fun x => c * halfSeries v N x := by
  funext x
  simp only [halfSeries, Finset.mul_sum, mul_assoc]

theorem halfMean_scale (w f : ℝ → ℝ) (t c : ℝ) :
    halfMean w (fun x => c * f x) t = c * halfMean w f t := by
  have he (x : ℝ) : w x * (c * f x) = c * (w x * f x) := mul_left_comm _ _ _
  simp only [halfMean, he]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem halfMass_scale (w f : ℝ → ℝ) (c : ℝ) :
    halfMass w (fun x => c * f x) = c ^ 2 * halfMass w f := by
  have he (x : ℝ) : w x * (c * f x) ^ 2 = c ^ 2 * (w x * f x ^ 2) := by ring
  simp only [halfMass, he, intervalIntegral.integral_const_mul]

theorem halfCenter_scale {w : ℝ → ℝ} {t : ℝ} (v : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    halfMass w (fun x => halfSeries (fun i => c * v i) N x -
      halfMean w (halfSeries (fun i => c * v i) N) t) =
      c ^ 2 * halfMass w (fun x => halfSeries v N x - halfMean w (halfSeries v N) t) := by
  simp only [halfSeries_scale, halfMean_scale, ← mul_sub]
  exact halfMass_scale w (fun x => halfSeries v N x - halfMean w (halfSeries v N) t) c

theorem halfCost_scale (v : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    halfCost (fun i => c * v i) N = c ^ 2 * halfCost v N := by
  unfold halfCost
  rw [mul_left_comm (c ^ 2) (Real.pi / 2), Finset.mul_sum (a := c ^ 2)]
  apply congrArg (fun z => Real.pi / 2 * z)
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

end SteklovOdd
