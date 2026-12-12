import Mathlib

/-!
Internal candidate for semantic logarithm bounds behind KThetaComparisonUpperRational.
No Lean run or axiom audit. Does not itself prove any H1 energy or zeta theorem.
The desired inequalities use elementary derivative monotonicity, not infinite series.
-/

open Set
namespace KTheta.AtanhDerivativeBounds
noncomputable section

def poly (t : ℝ) : ℝ := 2 * (t + t^3/3 + t^5/5 + t^7/7)
def remBound (t : ℝ) : ℝ := 2*t^9 / (9*(1-t^2))
def err (t : ℝ) : ℝ := Real.log (1+t) - Real.log (1-t) - poly t
def remErr (t : ℝ) : ℝ := remBound t - err t

/-- Differentiation of the truncation error on the open unit interval. -/
theorem hasDerivAt_err (t : ℝ) (ht : |t| < 1) :
    HasDerivAt err (2*t^8/(1-t^2)) t := by
  have hp : 1+t ≠ 0 := by have := abs_lt.mp ht; linarith
  have hm : 1-t ≠ 0 := by have := abs_lt.mp ht; linarith
  have hs : 1-t^2 ≠ 0 := by have := abs_lt.mp ht; nlinarith
  have hm' : 1 + -t ≠ 0 := by simpa only [sub_eq_add_neg] using hm
  have hs' : 1 + -(t^2) ≠ 0 := by simpa only [sub_eq_add_neg] using hs
  have hplus := ((hasDerivAt_id t).const_add (1:ℝ)).log hp
  have hminus := ((hasDerivAt_id t).neg.const_add (1:ℝ)).log hm
  have hpoly := (((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)).add
      ((hasDerivAt_pow 5 t).div_const 5)).add ((hasDerivAt_pow 7 t).div_const 7)
  have h := (hplus.sub hminus).sub (hpoly.const_mul 2)
  change HasDerivAt err
    (1/(1+t) - (-1/(1-t)) - 2*(1+(3:ℝ)*t^(3-1)/3+(5:ℝ)*t^(5-1)/5+(7:ℝ)*t^(7-1)/7)) t at h
  have hval : (1/(1+t) - (-1/(1-t)) - 2*(1+(3:ℝ)*t^(3-1)/3+(5:ℝ)*t^(5-1)/5+(7:ℝ)*t^(7-1)/7)) = 2*t^8/(1-t^2) := by
    (try simp only [← sub_eq_add_neg]) <;> (try field_simp [hp, hm, hm', hs, hs']) <;> ring
  rw [hval] at h
  exact h

/-- Differentiation of the gap between the rational remainder and error. -/
theorem hasDerivAt_remErr (t : ℝ) (ht : |t| < 1) :
    HasDerivAt remErr (4*t^10 / (9*(1-t^2)^2)) t := by
  have hs : 1-t^2 ≠ 0 := by have := abs_lt.mp ht; nlinarith
  have hd : 9*(1-t^2) ≠ 0 := mul_ne_zero (by norm_num) hs
  have hs' : 1 + -(t^2) ≠ 0 := by simpa only [sub_eq_add_neg] using hs
  have htop := (hasDerivAt_pow 9 t).const_mul (2:ℝ)
  have hbot := ((hasDerivAt_pow 2 t).neg.const_add (1:ℝ)).const_mul (9:ℝ)
  have h := (htop.div hbot hd).sub (hasDerivAt_err t ht)
  change HasDerivAt remErr
    ((2*((9:ℝ)*t^(9-1))*(9*(1-t^2)) - 2*t^9*(9 * -((2:ℝ)*t^(2-1)))) / (9*(1-t^2))^2 - 2*t^8/(1-t^2)) t at h
  have hval : ((2*((9:ℝ)*t^(9-1))*(9*(1-t^2)) - 2*t^9*(9 * -((2:ℝ)*t^(2-1)))) / (9*(1-t^2))^2 - 2*t^8/(1-t^2)) = 4*t^10/(9*(1-t^2)^2) := by
    (try simp only [← sub_eq_add_neg]) <;> (try field_simp [hs, hs', hd]) <;> ring
  rw [hval] at h
  exact h

/-- Any function with nonnegative derivative on [0,t] and value zero at 0
is nonnegative at t. Kept independent for both remainder functions. -/
theorem nonneg_of_hasDerivAt_on_segment (f f' : ℝ → ℝ)
    (t : ℝ) (ht : 0 ≤ t)
    (hzero : f 0 = 0)
    (hderiv : ∀ y ∈ Icc (0:ℝ) t, HasDerivAt f (f' y) y)
    (hpos : ∀ y ∈ Icc (0:ℝ) t, 0 ≤ f' y) : 0 ≤ f t := by
  have hcont : ContinuousOn f (Icc (0:ℝ) t) := by
    intro y hy
    exact (hderiv y hy).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc (0:ℝ) t)) := by
    intro y hy
    exact (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ y ∈ interior (Icc (0:ℝ) t), 0 ≤ deriv f y := by
    intro y hy
    rw [(hderiv y (interior_subset hy)).deriv]
    exact hpos y (interior_subset hy)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) t) hcont hdiff hderiv_nonneg
  have h := hmono (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩)
    (show t ∈ Icc (0:ℝ) t from ⟨ht, le_rfl⟩) ht
  simpa only [hzero] using h

/-- Both sides of the truncated logarithm bound, in t-coordinates. -/
theorem log_ratio_bounds (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    poly t ≤ Real.log (1+t) - Real.log (1-t) ∧
    Real.log (1+t) - Real.log (1-t) ≤ poly t + remBound t := by
  have hseg (y : ℝ) (hy : y ∈ Icc (0:ℝ) t) : |y| < 1 := by
    rw [abs_of_nonneg hy.1]
    linarith [hy.2]
  have hden (y : ℝ) (hy : y ∈ Icc (0:ℝ) t) : 0 < 1-y^2 := by
    have h := abs_lt.mp (hseg y hy)
    nlinarith
  have hL : 0 ≤ err t := by
    apply nonneg_of_hasDerivAt_on_segment err (fun y => 2*y^8/(1-y^2)) t ht0
    · simp [err, poly]
    · intro y hy; exact hasDerivAt_err y (hseg y hy)
    · intro y hy; exact div_nonneg (by positivity) (hden y hy).le
  have hU : 0 ≤ remErr t := by
    apply nonneg_of_hasDerivAt_on_segment remErr (fun y => 4*y^10/(9*(1-y^2)^2)) t ht0
    · simp [remErr, remBound, err, poly]
    · intro y hy; exact hasDerivAt_remErr y (hseg y hy)
    · intro y hy; exact div_nonneg (by positivity) (by positivity)
  dsimp [err] at hL
  dsimp [remErr, err] at hU
  constructor <;> linarith

/-- Convert the t-bounds to the rational certificate's interval 1 ≤ x ≤ 2. -/
theorem log_bounds_for_x (x : ℝ) (hx0 : 1 ≤ x) (hx1 : x ≤ 2) :
    let t := (x-1)/(x+1)
    poly t ≤ Real.log x ∧ Real.log x ≤ poly t + remBound t := by
  let t : ℝ := (x-1)/(x+1)
  have hxplus : 0 < x+1 := by linarith
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact div_nonneg (by linarith) hxplus.le
  have ht1 : t < 1 := by
    dsimp [t]
    exact (div_lt_one hxplus).2 (by linarith)
  have hp : 1+t ≠ 0 := by linarith
  have hm : 1-t ≠ 0 := by linarith
  have heq : 1+t = x*(1-t) := by
    dsimp [t]
    field_simp [ne_of_gt hxplus]
    <;> ring
  have hratio : (1+t)/(1-t) = x := (div_eq_iff hm).2 heq
  have hlog : Real.log (1+t) - Real.log (1-t) = Real.log x := by
    rw [← Real.log_div hp hm, hratio]
  have h := log_ratio_bounds t ht0 ht1
  rw [hlog] at h
  exact h

end
end KTheta.AtanhDerivativeBounds
