import OddZetaConditional.Zeta3Native.WeightedKernel
import OddZetaConditional.Zeta3Native.BeukersSource.Integral
import OddZetaConditional.Zeta3Native.BeukersSource.Bound

/-!
# Literal Beukers kernel as a native weighted moment

The cube kernel and weight below are the actual functions in the retained
Beukers triple integral. The retained finite-order integral identities
`JENN_eq_triple 0 0` and `J_ENN_rr 0` evaluate only the base weight. The retained
algebraic inequality `bound'` bounds the kernel by `1 / 24`.

Every higher moment is integrable, strictly positive, and geometrically bounded
by the new measure-only theorems in `WeightedKernel`. This module does not import
`BeukersSource.Basic`, and does not use any of its former upper-bound or
integrability proofs.

The two retained integral identities and the algebraic bound originate in
Junqi Liu and Jujian Zhang's `ahhwuhu/zeta_3_irrational`, commit
`e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1`.
-/

noncomputable section

open MeasureTheory

namespace Zeta3Native.BeukersKernel

def cube : Set (ℝ × ℝ × ℝ) :=
  Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

def cubeMeasure : Measure (ℝ × ℝ × ℝ) := volume.restrict cube

def denominator (x : ℝ × ℝ × ℝ) : ℝ :=
  1 - (1 - x.2.1 * x.2.2) * x.1

def kernel (x : ℝ × ℝ × ℝ) : ℝ :=
  x.2.1 * (1 - x.2.1) * x.2.2 * (1 - x.2.2) * x.1 * (1 - x.1) /
    denominator x

def weight (x : ℝ × ℝ × ℝ) : ℝ := 1 / denominator x

def moment (n : ℕ) : ℝ := ∫ x, kernel x ^ n * weight x ∂cubeMeasure

lemma measurableSet_cube : MeasurableSet cube :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

lemma ae_mem_cube : ∀ᵐ x ∂cubeMeasure, x ∈ cube :=
  ae_restrict_mem measurableSet_cube

lemma denominator_pos {x : ℝ × ℝ × ℝ} (hx : x ∈ cube) : 0 < denominator x := by
  rcases hx with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hz0, hz1⟩
  have hxy : 0 < x.2.1 * x.2.2 := mul_pos hy0 hz0
  have hlt : (1 - x.2.1 * x.2.2) * x.1 < x.1 := by
    exact (mul_lt_iff_lt_one_left hx0).2 (by linarith)
  unfold denominator
  linarith

lemma kernel_pos {x : ℝ × ℝ × ℝ} (hx : x ∈ cube) : 0 < kernel x := by
  have hd := denominator_pos hx
  rcases hx with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hz0, hz1⟩
  unfold kernel
  exact div_pos
    (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hy0 (sub_pos.mpr hy1)) hz0)
      (sub_pos.mpr hz1)) hx0) (sub_pos.mpr hx1)) hd

lemma kernel_le {x : ℝ × ℝ × ℝ} (hx : x ∈ cube) : kernel x ≤ (1 / 24 : ℝ) := by
  rcases hx with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hz0, hz1⟩
  exact (Zeta3Beukers.bound' x.2.1 x.2.2 x.1 hy0 hy1 hz0 hz1 hx0 hx1).le

lemma weight_pos {x : ℝ × ℝ × ℝ} (hx : x ∈ cube) : 0 < weight x :=
  one_div_pos.mpr (denominator_pos hx)

lemma kernel_pos_ae : ∀ᵐ x ∂cubeMeasure, 0 < kernel x :=
  ae_mem_cube.mono fun _ hx => kernel_pos hx

lemma kernel_nonneg_ae : ∀ᵐ x ∂cubeMeasure, 0 ≤ kernel x :=
  kernel_pos_ae.mono fun _ hx => hx.le

lemma kernel_le_ae : ∀ᵐ x ∂cubeMeasure, kernel x ≤ (1 / 24 : ℝ) :=
  ae_mem_cube.mono fun _ hx => kernel_le hx

lemma weight_pos_ae : ∀ᵐ x ∂cubeMeasure, 0 < weight x :=
  ae_mem_cube.mono fun _ hx => weight_pos hx

lemma weight_nonneg_ae : ∀ᵐ x ∂cubeMeasure, 0 ≤ weight x :=
  weight_pos_ae.mono fun _ hx => hx.le

lemma measurable_kernel : Measurable kernel := by
  unfold kernel denominator
  measurability

lemma measurable_weight : Measurable weight := by
  unfold weight denominator
  measurability

/-- Exact base-mass calculation, before any higher-moment domination. -/
lemma lintegral_weight :
    (∫⁻ x, ENNReal.ofReal (weight x) ∂cubeMeasure) =
      ENNReal.ofReal (2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) := by
  calc
    (∫⁻ x, ENNReal.ofReal (weight x) ∂cubeMeasure) = Zeta3Beukers.J_ENN 0 0 := by
      simpa only [cubeMeasure, cube, weight, denominator, pow_zero, mul_one] using
        (Zeta3Beukers.JENN_eq_triple 0 0).symm
    _ = ENNReal.ofReal (2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) := by
      simpa only [zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.sum_empty,
        mul_zero, sub_zero] using Zeta3Beukers.J_ENN_rr 0

lemma integrable_weight : Integrable weight cubeMeasure := by
  refine ⟨measurable_weight.aemeasurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal weight_nonneg_ae).2 ?_⟩
  rw [lintegral_weight]
  exact ENNReal.ofReal_lt_top

lemma integral_weight :
    (∫ x, weight x ∂cubeMeasure) = 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 := by
  rw [integral_eq_lintegral_of_nonneg_ae weight_nonneg_ae
    integrable_weight.aestronglyMeasurable, lintegral_weight]
  apply ENNReal.toReal_ofReal
  apply mul_nonneg (by norm_num)
  exact tsum_nonneg fun n => by positivity

lemma cubeMeasure_univ_pos : 0 < cubeMeasure Set.univ := by
  rw [cubeMeasure, Measure.restrict_apply_univ]
  simp only [cube, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_one, mul_one, zero_lt_one]

lemma moment_nonneg_ae (n : ℕ) :
    ∀ᵐ x ∂cubeMeasure, 0 ≤ kernel x ^ n * weight x :=
  WeightedKernel.pow_mul_nonneg_ae n kernel_nonneg_ae weight_nonneg_ae

/-- All higher-moment integrability comes from the independently evaluated base weight. -/
theorem integrable_moment (n : ℕ) :
    Integrable (fun x => kernel x ^ n * weight x) cubeMeasure :=
  WeightedKernel.integrable_pow_mul n measurable_kernel.aemeasurable integrable_weight
    kernel_nonneg_ae kernel_le_ae weight_nonneg_ae

theorem moment_pos (n : ℕ) : 0 < moment n :=
  WeightedKernel.integral_pow_mul_pos n (integrable_moment n)
    kernel_pos_ae weight_pos_ae cubeMeasure_univ_pos

theorem moment_upper (n : ℕ) :
    moment n ≤ 2 * (1 / 24 : ℝ) ^ n * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3 := by
  calc
    moment n ≤ (1 / 24 : ℝ) ^ n * ∫ x, weight x ∂cubeMeasure :=
      WeightedKernel.integral_pow_mul_le n measurable_kernel.aemeasurable
        integrable_weight kernel_nonneg_ae kernel_le_ae weight_nonneg_ae
    _ = 2 * (1 / 24 : ℝ) ^ n * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3 := by
      rw [integral_weight]
      ring

theorem lintegral_moment_upper (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (kernel x ^ n * weight x) ∂cubeMeasure) ≤
      ENNReal.ofReal (2 * (1 / 24 : ℝ) ^ n * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_moment n) (moment_nonneg_ae n)]
  exact ENNReal.ofReal_le_ofReal (moment_upper n)

end Zeta3Native.BeukersKernel
