import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! A kernel with uniformly square-integrable columns sends an integrable
density to an L² function. The square estimate uses the density itself as
a weight, so no square-integrability of the input is assumed. -/

namespace SteklovOdd

open Set Filter MeasureTheory

private theorem sun_row_square {ν : Measure ℝ} {v z : ℝ → ℝ}
    (hz : Integrable z ν) (he : Integrable (fun y => v y ^ 2 * |z y|) ν) :
    (∫ y, v y * z y ∂ν) ^ 2 ≤
      ((∫ y, |z y| ∂ν) + 1) * (∫ y, v y ^ 2 * |z y| ∂ν) := by
  let B := ∫ y, |z y| ∂ν
  let Y := ∫ y, v y * z y ∂ν
  have hp : 0 < B + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg (fun _ => abs_nonneg _)) one_pos
  by_cases h : Integrable (fun y => v y * z y) ν
  · have hb (y : ℝ) : 2*(B+1)*Y * (v y * z y) ≤
        (B+1)^2 * (v y ^ 2 * |z y|) + Y^2 * |z y| := by
      rcases le_total 0 (z y) with hy | hy
      · rw [abs_of_nonneg hy]
        linarith only [mul_nonneg hy (sq_nonneg ((B+1)*v y - Y))]
      · rw [abs_of_nonpos hy]
        linarith only [mul_nonneg (neg_nonneg.mpr hy) (sq_nonneg ((B+1)*v y + Y))]
    have hi := integral_mono (h.const_mul (2*(B+1)*Y))
      ((he.const_mul ((B+1)^2)).add (hz.abs.const_mul (Y^2))) hb
    simp only [Pi.add_apply] at hi
    rw [integral_const_mul, integral_add (he.const_mul ((B+1)^2)) (hz.abs.const_mul (Y^2)),
      integral_const_mul, integral_const_mul] at hi
    change 2*(B+1)*Y * Y ≤ (B+1)^2 * (∫ y, v y ^ 2 * |z y| ∂ν) + Y^2 * B at hi
    change Y^2 ≤ (B+1) * (∫ y, v y ^ 2 * |z y| ∂ν)
    apply le_of_mul_le_mul_left _ hp
    linarith only [hi, sq_nonneg Y]
  · rw [integral_undef h, zero_pow (show (2 : ℕ) ≠ 0 by decide)]
    exact mul_nonneg hp.le (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))

theorem sun_row_L2_of_columns {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {K : ℝ → ℝ → ℝ} {M : ℝ} {z : ℝ → ℝ}
    (hm : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hcol : ∀ᵐ y ∂ν, Integrable (fun x => K x y ^ 2) μ ∧ (∫ x, K x y ^ 2 ∂μ) ≤ M)
    (hz : Integrable z ν) :
    MemLp (fun x => ∫ y, K x y * z y ∂ν) 2 μ := by
  let H (p : ℝ × ℝ) := K p.1 p.2 ^ 2 * |z p.2|
  have hH : AEStronglyMeasurable H (μ.prod ν) := by
    simp only [H, pow_two]
    exact (hm.mul hm).aestronglyMeasurable.mul hz.abs.aestronglyMeasurable.comp_snd
  have hi : Integrable H (μ.prod ν) := by
    refine (integrable_prod_iff' hH).mpr ⟨?_, ?_⟩
    · filter_upwards [hcol] with y hy using hy.1.mul_const |z y|
    · refine (hz.abs.const_mul M).mono_nonneg hH.norm.prod_swap.integral_prod_right'
        (Eventually.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _))) ?_
      filter_upwards [hcol] with y hy
      have he (x : ℝ) : ‖H (x,y)‖ = K x y ^ 2 * |z y| :=
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      change (∫ x, ‖H (x,y)‖ ∂μ) ≤ M * |z y|
      simp only [he, integral_mul_const]
      exact mul_le_mul_of_nonneg_right hy.2 (abs_nonneg _)
  have hf : AEStronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2 * z p.2) (μ.prod ν) :=
    hm.aestronglyMeasurable.mul hz.aestronglyMeasurable.comp_snd
  have hI := hf.integral_prod_right'
  refine (memLp_two_iff_integrable_sq hI).mpr ?_
  refine (hi.integral_prod_left.const_mul ((∫ y, |z y| ∂ν) + 1)).mono_nonneg ?_
    (Eventually.of_forall fun _ => sq_nonneg _) ?_
  · simp only [pow_two]
    exact hI.mul hI
  · filter_upwards [hi.prod_right_ae] with x hx using sun_row_square (v := K x) hz hx

theorem sun_row_L2 {K : ℝ → ℝ → ℝ} {M l r : ℝ} {z : ℝ → ℝ}
    (hm : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hcol : ∀ y ∈ Ioo (0 : ℝ) Real.pi,
      IntegrableOn (fun x => K x y ^ 2) (Ioo (0 : ℝ) Real.pi) ∧
        (∫ x in Ioo (0 : ℝ) Real.pi, K x y ^ 2) ≤ M)
    (hsub : Ioo l r ⊆ Ioo (0 : ℝ) Real.pi) (hz : IntegrableOn z (Ioo l r)) :
    MemLp (fun x => ∫ y in Ioo l r, K x y * z y) 2
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
  refine sun_row_L2_of_columns (K := K) (M := M) (ν := volume.restrict (Ioo l r)) hm ?_ hz
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := l) (b := r))]
    with y hy using hcol y (hsub hy)

#print axioms sun_row_L2_of_columns
#print axioms sun_row_L2

end SteklovOdd
