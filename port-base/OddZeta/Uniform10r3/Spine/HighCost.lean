import OddZeta.Uniform10r3.Spine.Cancellation

/-! The contribution of primes above the pole radius, with the change of
the class-size constraint at the intermediate endpoint. -/
noncomputable section
namespace UniformOddZeta.Distance

def highCost (x A U p : ℝ) : ℝ :=
  -(2*x-1)^2/8 * max (2*A-p) 0 +
  (4*x-3)/2 * max (U-p) 0 +
  (if p ≤ U then (A + (11-4*x)*(U-A))/8 else 0) +
  (4*x-11)/8 * max (U-p) 0

theorem highCost_nonpos (x A U p : ℝ) (hx : 10/3 ≤ x) (ha : 0 ≤ A)
    (hu : A ≤ U) (hv : 14 * U = 17 * A) (hp : A ≤ p) :
    highCost x A U p ≤ 0 := by
  unfold highCost
  by_cases h : p ≤ U
  · have htwo : 0 ≤ 2*A-p := by linarith only [ha, hv, h]
    rw [if_pos h, max_eq_left htwo, max_eq_left (sub_nonneg.mpr h)]
    let B := (2*A-p)/2
    let D := 2*(U-p)
    have hD : 0 ≤ D := mul_nonneg (by norm_num) (sub_nonneg.mpr h)
    have hBD : 0 ≤ B-D := by
      unfold B D
      linarith only [ha, hv, hp]
    have hax : 0 ≤ x*A-(2*U-A) := by
      linarith only [ha, hu, hv, mul_le_mul_of_nonneg_right hx ha]
    calc
      _ = -((2*x-2)^2/4 * (B-D)) - (2*x-3)^2/4 * D - (x*A-(2*U-A))/2 := by
        unfold B D
        ring
      _ ≤ 0 := by
        have h₁ := mul_nonneg (div_nonneg (sq_nonneg (2*x-2)) (by norm_num : (0:ℝ) ≤ 4)) hBD
        have h₂ := mul_nonneg (div_nonneg (sq_nonneg (2*x-3)) (by norm_num : (0:ℝ) ≤ 4)) hD
        linarith only [h₁, h₂, hax]
  · have hzero : max (U-p) 0 = 0 := max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge h)))
    simp only [if_neg h, hzero, mul_zero, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
      (le_max_right _ _)

theorem highCost_shape (x : ℝ) :
    -(2*x-1)^2/8*(d^2/2) + (4*x-3)/2*(((1-d)/2)^2/2) +
      ((d + (11-4*x)*((1-d)/2))/8)*((1-d)/2) +
      (4*x-11)/8*(((1-d)/2)^2/2) =
    -((2*x-2)^2*(1-d)^2 + (2*x-1)^2*(2*d-1))/16 + classSaving x := by
  unfold classSaving
  ring

end UniformOddZeta.Distance
