import EmporerAllDimensions.DimensionFractal.Spine.Grid
import EmporerAllDimensions.DimensionFractal.Spine.BoxLimit
import EmporerAllDimensions.DimensionFractal.Spine.Segments
import Mathlib.Tactic.LinearCombination

/-!
# Scale series for the exact excess count

This generating function records occupied half-open grid cells. Its
coefficients differ from the multiplicities in the segment-length series.
-/

set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.DimensionFractal

open Filter
open scoped Topology

theorem boxCount_exact (r : ℕ) :
    4 * boxCount r + 4 * 3^r = 7 * 5^r + 1 :=
  box_formula boxCount boxCount_zero boxCount_succ r

theorem boxCount_normalized (r : ℕ) :
    (boxCount r : ℝ) / 5^r = 7/4 - (3/5:ℝ)^r + (1/4) * (1/5:ℝ)^r := by
  have he : (4:ℝ) * (boxCount r : ℝ) + 4 * 3^r = 7 * 5^r + 1 := by
    exact_mod_cast boxCount_exact r
  have h : (5:ℝ)^r ≠ 0 := by positivity
  rw [div_pow, div_pow, one_pow, div_eq_iff h, add_mul, sub_mul, div_mul_cancel₀ _ h,
    mul_assoc (1/4:ℝ), div_mul_cancel₀ _ h]
  linarith only [he]

/-- The leading coefficient belongs to this specified ternary grid. -/
theorem normalized_limit :
    Tendsto (fun r : ℕ => (boxCount r : ℝ) / 5^r) atTop (𝓝 (7/4 : ℝ)) := by
  have hc : Tendsto (fun _ : ℕ => (7/4 : ℝ)) atTop (𝓝 (7/4 : ℝ)) := tendsto_const_nhds
  have h₃ := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 3/5 by norm_num)
    (by norm_num)
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/5 by norm_num)
    (by norm_num)
  simpa only [boxCount_normalized, sub_zero, mul_zero, add_zero] using
    (hc.sub h₃).add (h₁.const_mul (1/4:ℝ))

theorem excess_box_limit :
    Tendsto (fun r : ℕ => Real.log (boxCount r : ℝ) / Real.log ((3:ℝ)^r))
      atTop (𝓝 (Real.log 5 / Real.log 3)) :=
  box_limit boxCount (box_bounds boxCount boxCount_exact)

theorem excess_box_rate (r : ℕ) (hr : 0 < r) :
    Real.log 5 / Real.log 3 ≤ Real.log (boxCount r : ℝ) / Real.log ((3:ℝ)^r) ∧
    Real.log (boxCount r : ℝ) / Real.log ((3:ℝ)^r) ≤
      Real.log 5 / Real.log 3 + (Real.log 2 / Real.log 3) / (r : ℝ) :=
  box_log_bounds r _ hr (box_bounds boxCount boxCount_exact r)

/-- A partial fraction formula in the variable q = exp(-s log 3). -/
def boxFunction (q : ℂ) : ℂ :=
  (7/4) * (1-5*q)⁻¹ - (1-3*q)⁻¹ + (1/4) * (1-q)⁻¹

private theorem box_term (q : ℂ) (r : ℕ) :
    (boxCount r : ℂ) * q^r = 7/4 * (5*q)^r - (3*q)^r + 1/4 * q^r := by
  have he : (4:ℂ) * (boxCount r : ℂ) + 4 * 3^r = 7 * 5^r + 1 := by
    exact_mod_cast boxCount_exact r
  rw [mul_pow, mul_pow]
  linear_combination (q^r / 4) * he

theorem box_series (q : ℂ) (h : ‖5*q‖ < 1) :
    HasSum (fun r : ℕ => (boxCount r : ℂ) * q^r) (boxFunction q) := by
  have h5 : 5 * ‖q‖ < 1 := by simpa only [norm_mul, Complex.norm_ofNat] using h
  have h3 : ‖3*q‖ < 1 := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith only [h5]
  have h1 : ‖q‖ < 1 := by linarith only [h5]
  have t := (((hasSum_geometric_of_norm_lt_one h).mul_left (7/4:ℂ)).sub
    (hasSum_geometric_of_norm_lt_one h3)).add
      ((hasSum_geometric_of_norm_lt_one h1).mul_left (1/4:ℂ))
  simp only [box_term, boxFunction]
  exact t

/-- Each denominator has a vertical lattice of zeros. -/
theorem scale_zero (a : ℝ) (ha : 0 < a) (s : ℂ) :
    1 - (a:ℂ) * scaleFactor s = 0 ↔
      ∃ k : ℤ, s * (Real.log 3 : ℂ) = (Real.log a : ℂ) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
  have he : Complex.exp (Real.log a : ℂ) = (a:ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log ha]
  rw [sub_eq_zero, scaleFactor, Complex.exp_neg, ← div_eq_mul_inv,
    eq_div_iff (Complex.exp_ne_zero _), one_mul, ← Complex.exp_eq_exp_iff_exists_int, he]

theorem scale_deriv (a s : ℂ) (hs : 1 - a * scaleFactor s = 0) :
    HasDerivAt (fun z => 1 - a * scaleFactor z) (Real.log 3 : ℂ) s := by
  have hl : HasDerivAt (fun z : ℂ => -(z * (Real.log 3 : ℂ)))
      (-(Real.log 3 : ℂ)) s := by
    have h := ((hasDerivAt_id' s).mul_const (Real.log 3 : ℂ)).neg
    rw [one_mul] at h
    exact h
  have hd : HasDerivAt (fun z => 1 - a * scaleFactor z)
      (-(a * (scaleFactor s * (-(Real.log 3 : ℂ))))) s :=
    (hl.cexp.const_mul a).const_sub 1
  have h₁ : a * scaleFactor s = 1 := (sub_eq_zero.mp hs).symm
  rw [← mul_assoc, h₁, one_mul, neg_neg] at hd
  exact hd

end EmporerAllDimensions.DimensionFractal

end
