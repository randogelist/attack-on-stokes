import GL2FixedGap.main

/-!
BX09. Positivity to the left of the initial half-plane of absolute
convergence. A Taylor disk tangent to Re s = 1 suffices at each real
point y > 1, so no continuation across that boundary is needed.
-/
set_option autoImplicit false
noncomputable section

namespace GL2RankinSelbergProducts.Forward

open scoped ComplexOrder

/-- Positivity of an analytic continuation of a series with nonnegative
coefficients, assuming only analyticity in the open right half-plane. -/
theorem nonneg_halfplane {F : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ F {z : ℂ | 1 < z.re})
    {a : ℕ → ℂ} (hpos : 0 ≤ a) {x : ℝ} (hb : LSeries.abscissaOfAbsConv a ≤ x)
    (he : {z : ℂ | x < z.re}.EqOn F (LSeries a)) {y : ℝ} (hy : 1 < y) :
    0 ≤ F (y : ℂ) := by
  let c : ℝ := max x y + 1
  have hxc : x < c := (le_max_left x y).trans_lt (lt_add_one _)
  have hyc : y < c := (le_max_right x y).trans_lt (lt_add_one _)
  have hab : LSeries.abscissaOfAbsConv a < c := hb.trans_lt (by exact_mod_cast hxc)
  have hcx : (c : ℂ) ∈ {z : ℂ | x < z.re} := by
    change x < (c : ℂ).re
    simpa only [Complex.ofReal_re] using hxc
  have hopen : IsOpen {z : ℂ | x < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => F (-z))
      (Metric.ball (-(c : ℂ)) (c - 1)) := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hlt := (Complex.re_le_norm _).trans_lt hz
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at hlt
    have hs : 1 < (-z).re := by
      rw [Complex.neg_re]
      linarith
    exact ((ha (-z) hs).differentiableAt.comp z
      differentiable_neg.differentiableAt).differentiableWithinAt
  have hsign : ∀ n : ℕ, 0 ≤ iteratedDeriv n (fun z : ℂ => F (-z)) (-(c : ℂ)) := by
    intro n
    simpa only [iteratedDeriv_comp_neg, neg_neg, smul_eq_mul,
      he.iteratedDeriv_of_isOpen hopen n hcx] using
        LSeries.iteratedDeriv_alternating hpos hab n
  have hle : -(c : ℂ) ≤ -(y : ℂ) := neg_le_neg (by exact_mod_cast hyc.le)
  have hmem : -(y : ℂ) ∈ Metric.ball (-(c : ℂ)) (c - 1) := by
    have heq : -(y : ℂ) - -(c : ℂ) = ((c - y : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub]
      ring
    rw [Metric.mem_ball, Complex.dist_eq, heq, Complex.norm_of_nonneg (sub_nonneg.mpr hyc.le)]
    linarith
  simpa only [neg_neg] using hdiff.nonneg_of_iteratedDeriv_nonneg hsign hle hmem

end GL2RankinSelbergProducts.Forward
end
