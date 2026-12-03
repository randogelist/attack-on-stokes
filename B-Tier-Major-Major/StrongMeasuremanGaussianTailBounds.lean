import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Exponential moments of the original finite real Gaussian blocks in the
fixed-law budget estimate. The weights include both spectral variance and
any Sobolev multiplier of interest. -/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace StrongMeasureman

theorem standardNormal_exp_square (b : ℝ) (hb : b < 1 / 2) :
    (∫ x : ℝ, exp (b * x ^ 2) ∂gaussianReal 0 1) = (√(1 - 2*b))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, mul_assoc,
    ← Real.exp_add]
  have h (x : ℝ) : -x^2 / 2 + b * x^2 = -(1/2-b)*x^2 := by ring
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian, ← div_eq_inv_mul]
  have hp := Real.pi_pos
  have hpos : 0 < 1/2-b := by linarith
  have hd : 0 < 1-2*b := by linarith
  rw [← Real.sqrt_div (by positivity), ← Real.sqrt_inv]
  congr 1
  field_simp

/-- Exact product moment for a finite set of coordinates under its product law. -/
theorem gaussianBlock_exp_square {ι : Type*} [Fintype ι] (b : ι → ℝ)
    (hb : ∀ i, b i < 1 / 2) :
    (∫ x : ι → ℝ, exp (∑ i, b i * (x i)^2) ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) =
      ∏ i, (√(1-2*b i))⁻¹ := by
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun (i : ι) (x : ℝ) ↦ exp (b i * x ^ 2))]
  exact Finset.prod_congr rfl fun i _ ↦ standardNormal_exp_square _ (hb i)

/-- The weighted-square moment bound used in the Chernoff estimates. -/
theorem gaussianBlock_exp_square_le {ι : Type*} [Fintype ι] (b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hmax : ∀ i, b i ≤ 1 / 4) :
    (∫ x : ι → ℝ, exp (∑ i, b i * (x i)^2) ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) ≤
      exp (2 * ∑ i, b i) := by
  rw [gaussianBlock_exp_square b (fun i ↦ lt_of_le_of_lt (hmax i) (by norm_num))]
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod (fun _ _ ↦ by positivity)
  intro i _
  have hx : 0 < 1-2*b i := by linarith [hmax i]
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have hinv : (1-2*b i)⁻¹ ≤ 1+4*b i := by
    rw [inv_eq_one_div, div_le_iff₀ hx]
    nlinarith [mul_nonneg (hb i) (sub_nonneg.mpr (hmax i))]
  rw [← Real.exp_log (inv_pos.mpr (Real.sqrt_pos.2 hx)), Real.exp_le_exp,
    Real.log_inv, Real.log_sqrt hx.le]
  linarith

/-- The probability bound for a weighted sum of squares in normalized units. -/
theorem gaussianBlock_square_tail {ι : Type*} [Fintype ι] (b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hmax : ∀ i, b i ≤ 1 / 4) (t : ℝ) :
    (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).real
      {x | 2 * (∑ i, b i) + t ≤ ∑ i, b i * (x i)^2} ≤ exp (-t) := by
  let μ := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  let Y := fun (x : ι → ℝ) ↦ ∑ i, b i * (x i)^2
  have hpos : 0 < ∫ x, exp (Y x) ∂μ := by
    rw [show (∫ x, exp (Y x) ∂μ) = _ from gaussianBlock_exp_square b
      (fun i ↦ lt_of_le_of_lt (hmax i) (by norm_num))]
    apply Finset.prod_pos
    intro i _
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hmax i]))
  have hi : Integrable (fun x ↦ exp (1 * Y x)) μ := by
    simp only [one_mul]
    by_contra hn
    exact hpos.ne' (integral_undef hn)
  have hm := measure_ge_le_exp_mul_mgf (2 * (∑ i, b i) + t) (by norm_num : (0:ℝ) ≤ 1) hi
  simp only [mgf, one_mul, neg_one_mul] at hm
  refine hm.trans ?_
  calc
    _ ≤ exp (-(2 * (∑ i, b i) + t)) * exp (2 * ∑ i, b i) :=
      mul_le_mul_of_nonneg_left (gaussianBlock_exp_square_le b hb hmax) (exp_pos _).le
    _ = exp (-t) := by rw [← Real.exp_add]; congr 1; ring

#print axioms gaussianBlock_square_tail
#print axioms standardNormal_exp_square
#print axioms gaussianBlock_exp_square_le
end StrongMeasureman
