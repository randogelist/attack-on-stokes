import Mathlib

/-! A rational upper bound on the cosine and a weighted mean inequality. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Energy
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem half_angle (y : ℝ) (hy : 0 ≤ y) (hu : y ≤ 1) :
    Real.cos (2*y) ≤ 1 - 2*y^2 + (2/3)*y^4 := by
  have hc : y^3 ≤ y := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hu 2) hy
    rw [one_pow, one_mul, ← pow_succ] at hh
    exact hh
  have hp : 0 ≤ y - y^3/6 := by linarith only [hy,hc]
  have hs := pow_le_pow_left₀ hp (Real.sin_ge_sub_cube hy) 2
  rw [Real.cos_two_mul_eq_one_sub]
  nlinarith only [hs, sq_nonneg (y^3)]

private theorem positive_cos_bound (x : ℝ) (hp : 0 ≤ x) (hx : x ≤ 1/2) :
    Real.cos (Real.pi*x) ≤ 1 - (492/100)*x^2 + (41/10)*x^4 := by
  have hy : Real.pi*x/2 ≤ 1 := by
    have h := mul_le_mul Real.pi_lt_four.le hx hp (by norm_num)
    linarith only [h]
  have h := half_angle (Real.pi*x/2) (by positivity) hy
  rw [show 2*(Real.pi*x/2) = Real.pi*x by ring] at h
  have h₂ : (492:ℝ)/100 ≤ Real.pi^2/2 := by
    have hπ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) Real.pi_gt_d2.le 2
    norm_num at hπ
    linarith only [hπ]
  have h₄ : Real.pi^4/24 ≤ (41:ℝ)/10 := by
    have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 4
    norm_num at hπ
    linarith only [hπ]
  refine h.trans ?_
  calc
    _ = 1 - (Real.pi^2/2)*x^2 + (Real.pi^4/24)*x^4 := by ring
    _ ≤ _ := add_le_add
      (sub_le_sub_left (mul_le_mul_of_nonneg_right h₂ (sq_nonneg x)) 1)
      (mul_le_mul_of_nonneg_right h₄ (by positivity))

theorem cos_bound (x : ℝ) (hx : |x| ≤ 1/2) :
    Real.cos (Real.pi*x) ≤ 1 - (492/100)*x^2 + (41/10)*x^4 := by
  have h := positive_cos_bound |x| (abs_nonneg x) hx
  rcases le_total 0 x with hpos | hneg
  · rwa [abs_of_nonneg hpos] at h
  · rw [abs_of_nonpos hneg, mul_neg, Real.cos_neg,
      show (-x)^2 = x^2 by ring, show (-x)^4 = x^4 by ring] at h
    exact h

private theorem mean_poly (u : ℝ) (hp : 0 ≤ u) (hu : u ≤ 1/4) :
    (1+(32/27)*u)*((1+u/20) + 2*(1-(492/100)*u+(41/10)*u^2)*(1+9*u/20) +
      (1+81*u/20)) ≤ 4 := by
  have h₂ := mul_le_mul_of_nonneg_right hu hp
  have h₃ := mul_le_mul_of_nonneg_right hu (sq_nonneg u)
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hu 2) (sq_nonneg u)
  nlinarith only [hp, sq_nonneg u, h₂, h₃, h₄]

theorem mean_bound (x : ℝ) (hx : |x| ≤ 1/2) :
    (1+(32/27)*x^2)*((1+x^2/20) + 2 * Real.cos (Real.pi*x) * (1+9*x^2/20) +
      (1+81*x^2/20)) ≤ 4 := by
  have hs := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hs
  have hu : x^2 ≤ (1:ℝ)/4 := hs.trans (by norm_num)
  have hc := cos_bound x hx
  rw [show x^4 = (x^2)^2 by ring] at hc
  refine le_trans ?_ (mean_poly (x^2) (sq_nonneg x) hu)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)

#print axioms cos_bound
#print axioms mean_bound
end CollatzDeltaOne.Positive.Sharp.Energy
end
