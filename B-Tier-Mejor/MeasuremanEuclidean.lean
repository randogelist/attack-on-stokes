import MeasuremanContinuation
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

open Filter FourierTransform LineDeriv MeasureTheory
open scoped SchwartzMap Topology ENNReal ComplexConjugate

namespace Measureman

/-- On Euclidean Schwartz functions, Fourier transform takes a physical
bilinear product to convolution of the two transformed inputs. -/
theorem euclidean_fourier_pairing
    {V E F G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (B : E →L[ℂ] F →L[ℂ] G) (f : 𝓢(V, E)) (g : 𝓢(V, F)) :
    𝓕 (SchwartzMap.pairing B f g) = SchwartzMap.convolution B (𝓕 f) (𝓕 g) := by
  let c := SchwartzMap.convolution B (𝓕 f) (𝓕 g)
  have hc : 𝓕⁻ c = SchwartzMap.pairing B f g := by
    ext x
    change (𝓕 c) (-x) = _
    rw [show 𝓕 c = SchwartzMap.pairing B (𝓕 (𝓕 f)) (𝓕 (𝓕 g)) from
      SchwartzMap.fourier_convolution B _ _]
    change B ((𝓕 (𝓕 f)) (-x)) ((𝓕 (𝓕 g)) (-x)) = B (f x) (g x)
    change B ((𝓕⁻ (𝓕 f)) x) ((𝓕⁻ (𝓕 g)) x) = _
    simp
  rw [← hc, fourier_fourierInv_eq]

/-- Each directional derivative of a tensor component is multiplication
of its Fourier convolution by the corresponding divergence symbol. -/
theorem euclidean_fourier_derivative_pairing
    {V E F G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (B : E →L[ℂ] F →L[ℂ] G) (f : 𝓢(V, E)) (g : 𝓢(V, F)) (m : V) :
    𝓕 (∂_{m} (SchwartzMap.pairing B f g)) =
      (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM G (inner ℝ · m)
        (SchwartzMap.convolution B (𝓕 f) (𝓕 g)) := by
  rw [SchwartzMap.fourier_lineDerivOp_eq, euclidean_fourier_pairing]

/-- At a nonzero frequency the pressure symbol removes exactly the
longitudinal part of the unprojected forcing. The derivative symbol
is σ times the frequency vector, with σ = 2πi in our convention. -/
theorem euclidean_pressure_projection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (frequency forcing : E) (hfrequency : frequency ≠ 0)
    (σ : ℂ) (hσ : σ ≠ 0) :
    forcing +
        (σ * (-inner ℂ frequency forcing / (σ * ((‖frequency‖ ^ 2 : ℝ) : ℂ)))) • frequency =
      (Submodule.span ℂ {frequency})ᗮ.starProjection forcing := by
  have hnorm : (‖frequency‖ ^ 2 : ℝ) ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr hfrequency)
  have hden : ((‖frequency‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnorm
  have hscalar : σ * (-inner ℂ frequency forcing / (σ * ((‖frequency‖ ^ 2 : ℝ) : ℂ))) =
      -(inner ℂ frequency forcing / ((‖frequency‖ ^ 2 : ℝ) : ℂ)) := by
    field_simp [hσ, hden]
  have hproj : (Submodule.span ℂ {frequency}).starProjection forcing =
      (inner ℂ frequency forcing / ((‖frequency‖ ^ 2 : ℝ) : ℂ)) • frequency :=
    Submodule.starProjection_singleton ℂ (v := frequency) forcing
  rw [hscalar, neg_smul, ← hproj]
  have hsplit := (Submodule.span ℂ {frequency}).starProjection_add_starProjection_orthogonal forcing
  nth_rw 1 [← hsplit]
  abel

/-- If the divergence contributes one output-frequency factor, the
pressure coefficient is bounded uniformly even close to zero. -/
theorem euclidean_pressure_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (frequency forcing : E) (hfrequency : frequency ≠ 0)
    (σ : ℂ) (hσ : σ ≠ 0) {M : ℝ} (hforcing : ‖forcing‖ ≤ ‖frequency‖ * M) :
    ‖-inner ℂ frequency forcing / (σ * ((‖frequency‖ ^ 2 : ℝ) : ℂ))‖ ≤ M / ‖σ‖ := by
  have hr : 0 < ‖frequency‖ := norm_pos_iff.mpr hfrequency
  have hs : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
  rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  apply (div_le_iff₀ (mul_pos hs (pow_pos hr _))).mpr
  calc
    ‖inner ℂ frequency forcing‖ ≤ ‖frequency‖ * ‖forcing‖ := norm_inner_le_norm _ _
    _ ≤ ‖frequency‖ * (‖frequency‖ * M) := mul_le_mul_of_nonneg_left hforcing hr.le
    _ = M / ‖σ‖ * (‖σ‖ * ‖frequency‖ ^ 2) := by
      field_simp [ne_of_gt hs]

/-- Any square-integrable weighted majorant for the divergence quotient
also controls the weighted pressure. The coefficient is zero at frequency zero. -/
theorem memLp_euclidean_pressure {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ : Measure X)
    {frequency forcing : X → E} (hfreq : Measurable frequency) (hforce : Measurable forcing)
    (σ : ℂ) (hσ : σ ≠ 0) {weight majorant : X → ℝ} (hw : Measurable weight)
    (hw0 : ∀ x, 0 ≤ weight x) (hM0 : ∀ x, 0 ≤ majorant x)
    (hM : MemLp (fun x => weight x * majorant x) 2 μ)
    (hforcing : ∀ x, ‖forcing x‖ ≤ ‖frequency x‖ * majorant x) :
    MemLp (fun x => (weight x : ℂ) *
      (-inner ℂ (frequency x) (forcing x) / (σ * ((‖frequency x‖ ^ 2 : ℝ) : ℂ)))) 2 μ := by
  let pressure (x : X) :=
    -inner ℂ (frequency x) (forcing x) / (σ * ((‖frequency x‖ ^ 2 : ℝ) : ℂ))
  have hi : Measurable (fun x => inner ℂ (frequency x) (forcing x)) :=
    (continuous_inner (𝕜 := ℂ)).measurable.comp (hfreq.prodMk hforce)
  have hp : Measurable pressure := by
    exact hi.neg.div (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (hfreq.norm.pow_const 2)))
  have hb (x : X) : ‖pressure x‖ ≤ majorant x / ‖σ‖ := by
    by_cases hz : frequency x = 0
    · simpa [pressure, hz] using div_nonneg (hM0 x) (norm_nonneg σ)
    · exact euclidean_pressure_norm_le _ _ hz σ hσ (hforcing x)
  apply (hM.const_mul (‖σ‖⁻¹)).mono'
    ((Complex.continuous_ofReal.measurable.comp hw).mul hp).aestronglyMeasurable
  filter_upwards with x
  change ‖(weight x : ℂ) * pressure x‖ ≤ ‖σ‖⁻¹ * (weight x * majorant x)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 x)]
  calc
    weight x * ‖pressure x‖ ≤ weight x * (majorant x / ‖σ‖) :=
      mul_le_mul_of_nonneg_left (hb x) (hw0 x)
    _ = ‖σ‖⁻¹ * (weight x * majorant x) := by rw [div_eq_mul_inv]; ring

/-- The weighted pressure follows from L¹ and weighted L² of the
velocity amplitude and the pointwise Fourier divergence estimate. -/
theorem memLp_euclidean_pressure_of_amplitude {F E : Type*}
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure F) [SFinite μ] [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    [μ.IsAddRightInvariant] {frequency forcing : F → E}
    (hfreq : Measurable frequency) (hforce : Measurable forcing)
    (σ : ℂ) (hσ : σ ≠ 0) {amplitude : F → ℝ} (ha : Measurable amplitude)
    (ha0 : ∀ x, 0 ≤ amplitude x) (hL1 : Integrable amplitude μ)
    (hL2 : MemLp amplitude 2 μ) (m : ℕ)
    (hweighted : MemLp (fun x => (1 + ‖x‖) ^ m * amplitude x) 2 μ)
    (hforcing : ∀ x, ‖forcing x‖ ≤ ‖frequency x‖ *
      (∫ y, amplitude y * amplitude (x - y) ∂μ)) :
    MemLp (fun x => (((1 + ‖x‖) ^ m : ℝ) : ℂ) *
      (-inner ℂ (frequency x) (forcing x) / (σ * ((‖frequency x‖ ^ 2 : ℝ) : ℂ)))) 2 μ := by
  have hfiber (x : F) : Integrable (fun y => amplitude y * amplitude (x - y)) μ := by
    have habs : (fun y => ‖amplitude y‖ * ‖amplitude (x - y)‖) =
        (fun y => amplitude y * amplitude (x - y)) := by
      funext y
      rw [Real.norm_of_nonneg (ha0 y), Real.norm_of_nonneg (ha0 (x - y))]
    rw [← habs]
    exact integrable_convolutionAmplitude μ hL2 hL2 x
  exact memLp_euclidean_pressure μ hfreq hforce σ hσ
    (by fun_prop) (by intro x; positivity)
    (fun x => integral_nonneg fun y => mul_nonneg (ha0 y) (ha0 (x - y)))
    (memLp_weighted_convolution μ ha ha0 hL1 m hweighted hfiber) hforcing

private theorem norm_scalarConvolution_le {F : Type*} [MeasurableSpace F] [AddGroup F]
    [MeasurableAdd₂ F] [MeasurableNeg F] (μ : Measure F)
    [μ.IsNegInvariant] [μ.IsAddLeftInvariant] {f g : F → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (x : F) :
    ‖∫ y, f y * g (x - y) ∂μ‖ ≤
      Real.sqrt (∫ y, ‖f y‖ ^ 2 ∂μ) * Real.sqrt (∫ y, ‖g y‖ ^ 2 ∂μ) := by
  have hshift := μ.measurePreserving_sub_left x
  have hc : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f)
    (g := fun y => g (x - y)) hc (by simpa using hf)
    (by simpa [Function.comp_def] using hg.comp_measurePreserving hshift)
  have heq : (∫ y, ‖g (x - y)‖ ^ (2 : ℕ) ∂μ) = ∫ y, ‖g y‖ ^ (2 : ℕ) ∂μ :=
    hshift.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding (fun y => ‖g y‖ ^ 2)
  calc
    ‖∫ y, f y * g (x - y) ∂μ‖ ≤ ∫ y, ‖f y * g (x - y)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ _ := by
      simp only [Real.rpow_two, heq] at hholder
      simpa only [norm_mul, Real.sqrt_eq_rpow] using hholder

/-- Componentwise Fourier convolutions converge uniformly under L²
approximation, via a bound independent of the output frequency. -/
theorem norm_scalarConvolution_sub_le {F : Type*}
    [MeasurableSpace F] [AddGroup F] [MeasurableAdd₂ F] [MeasurableNeg F]
    (μ : Measure F) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    {f₁ f₂ g₁ g₂ : F → ℂ}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ)
    (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ) (x : F) :
    ‖(∫ y, f₁ y * f₂ (x - y) ∂μ) - (∫ y, g₁ y * g₂ (x - y) ∂μ)‖ ≤
      Real.sqrt (∫ y, ‖f₁ y - g₁ y‖ ^ 2 ∂μ) * Real.sqrt (∫ y, ‖f₂ y‖ ^ 2 ∂μ) +
      Real.sqrt (∫ y, ‖g₁ y‖ ^ 2 ∂μ) * Real.sqrt (∫ y, ‖f₂ y - g₂ y‖ ^ 2 ∂μ) := by
  have hshift := μ.measurePreserving_sub_left x
  have intProd {a b : F → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      Integrable (fun y => a y * b (x - y)) μ :=
    ha.integrable_mul (hb.comp_measurePreserving hshift)
  let A (y : F) := (f₁ y - g₁ y) * f₂ (x - y)
  let B (y : F) := g₁ y * (f₂ (x - y) - g₂ (x - y))
  have hA : Integrable A μ := intProd (hf₁.sub hg₁) hf₂
  have hB : Integrable B μ := intProd hg₁ (hf₂.sub hg₂)
  have hin : (∫ y, f₁ y * f₂ (x - y) ∂μ) - (∫ y, g₁ y * g₂ (x - y) ∂μ) =
      (∫ y, A y ∂μ) + (∫ y, B y ∂μ) := by
    rw [← integral_sub (intProd hf₁ hf₂) (intProd hg₁ hg₂), ← integral_add hA hB]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [A, B]
    ring
  rw [hin]
  apply (norm_add_le _ _).trans
  exact add_le_add (norm_scalarConvolution_le μ (hf₁.sub hg₁) hf₂ x)
    (norm_scalarConvolution_le μ hg₁ (hf₂.sub hg₂) x)

/-- The Fourier transform of an approximated tensor component agrees
almost everywhere with the convolution of the two L² input limits,
provided the transformed products converge almost everywhere. -/
theorem ae_eq_scalarConvolution_of_approximation {F : Type*}
    [MeasurableSpace F] [AddGroup F] [MeasurableAdd₂ F] [MeasurableNeg F]
    (μ : Measure F) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    {f₁ f₂ tensor : F → ℂ} {g₁ g₂ : ℕ → F → ℂ}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ)
    (hg₁ : ∀ n, MemLp (g₁ n) 2 μ) (hg₂ : ∀ n, MemLp (g₂ n) 2 μ)
    {bound : ℝ}
    (hbound : Tendsto (fun n => Real.sqrt (∫ y, ‖g₂ n y‖ ^ 2 ∂μ)) atTop (𝓝 bound))
    (h₁ : Tendsto (fun n => Real.sqrt (∫ y, ‖g₁ n y - f₁ y‖ ^ 2 ∂μ)) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => Real.sqrt (∫ y, ‖g₂ n y - f₂ y‖ ^ 2 ∂μ)) atTop (𝓝 0))
    (htensor : ∀ᵐ x ∂μ,
      Tendsto (fun n => ∫ y, g₁ n y * g₂ n (x - y) ∂μ) atTop (𝓝 (tensor x))) :
    ∀ᵐ x ∂μ, tensor x = ∫ y, f₁ y * f₂ (x - y) ∂μ := by
  filter_upwards [htensor] with x hx
  apply tendsto_nhds_unique hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_scalarConvolution_sub_le μ (hg₁ n) (hg₂ n) hf₁ hf₂ x) ?_
  simpa only [zero_mul, mul_zero, add_zero] using
    (h₁.mul hbound).add ((tendsto_const_nhds (x := Real.sqrt (∫ y, ‖f₁ y‖ ^ 2 ∂μ))).mul h₂)

/-- An L² limit of the transformed tensors suffices to identify the
limiting Fourier convolution, by extracting one almost-everywhere
convergent subsequence. -/
theorem ae_eq_scalarConvolution_of_L2_approximation {F : Type*}
    [MeasurableSpace F] [AddGroup F] [MeasurableAdd₂ F] [MeasurableNeg F]
    (μ : Measure F) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    {f₁ f₂ : F → ℂ} {g₁ g₂ : ℕ → F → ℂ}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ)
    (hg₁ : ∀ n, MemLp (g₁ n) 2 μ) (hg₂ : ∀ n, MemLp (g₂ n) 2 μ)
    {bound : ℝ}
    (hbound : Tendsto (fun n => Real.sqrt (∫ y, ‖g₂ n y‖ ^ 2 ∂μ)) atTop (𝓝 bound))
    (h₁ : Tendsto (fun n => Real.sqrt (∫ y, ‖g₁ n y - f₁ y‖ ^ 2 ∂μ)) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => Real.sqrt (∫ y, ‖g₂ n y - f₂ y‖ ^ 2 ∂μ)) atTop (𝓝 0))
    {products : ℕ → Lp ℂ 2 μ} {tensor : Lp ℂ 2 μ}
    (hprod : Tendsto products atTop (𝓝 tensor))
    (hformula : ∀ n, ∀ᵐ x ∂μ,
      products n x = ∫ y, g₁ n y * g₂ n (x - y) ∂μ) :
    ∀ᵐ x ∂μ, tensor x = ∫ y, f₁ y * f₂ (x - y) ∂μ := by
  let : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨subseq, hmono, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hprod).exists_seq_tendsto_ae
  have hsub := hmono.tendsto_atTop
  apply ae_eq_scalarConvolution_of_approximation μ hf₁ hf₂
    (fun n => hg₁ (subseq n)) (fun n => hg₂ (subseq n))
    (hbound.comp hsub) (h₁.comp hsub) (h₂.comp hsub)
  filter_upwards [hae, ae_all_iff.mpr hformula] with x hx hform
  simpa only [← hform] using hx

private theorem l2_norm_eq_sqrt {F E : Type*} [NormedAddCommGroup E] [MeasurableSpace F] {μ : Measure F}
    (f : Lp E 2 μ) : ‖f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) (Lp.memLp f)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  exact ENNReal.toReal_ofReal (Real.sqrt_nonneg _)

private theorem l2_sub_norm_eq_sqrt {F : Type*} [MeasurableSpace F] {μ : Measure F}
    (f g : Lp ℂ 2 μ) : ‖f - g‖ = Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) := by
  rw [l2_norm_eq_sqrt]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g] with x hx
  simpa only [Pi.sub_apply] using congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ)) hx

/-- All input and tensor convergence can be stated in the native L²
space. The convolution identity holds for any chosen representatives. -/
theorem ae_eq_scalarConvolution_of_Lp_limits {F : Type*}
    [MeasurableSpace F] [AddGroup F] [MeasurableAdd₂ F] [MeasurableNeg F]
    (μ : Measure F) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    {f₁ f₂ tensor : Lp ℂ 2 μ} {g₁ g₂ products : ℕ → Lp ℂ 2 μ}
    (h₁ : Tendsto g₁ atTop (𝓝 f₁)) (h₂ : Tendsto g₂ atTop (𝓝 f₂))
    (hproducts : Tendsto products atTop (𝓝 tensor))
    (hformula : ∀ n, ∀ᵐ x ∂μ,
      products n x = ∫ y, g₁ n y * g₂ n (x - y) ∂μ) :
    ∀ᵐ x ∂μ, tensor x = ∫ y, f₁ y * f₂ (x - y) ∂μ := by
  apply ae_eq_scalarConvolution_of_L2_approximation μ (Lp.memLp f₁) (Lp.memLp f₂)
    (fun n => Lp.memLp (g₁ n)) (fun n => Lp.memLp (g₂ n)) (bound := ‖f₂‖) _ _ _ hproducts hformula
  · simpa only [← l2_norm_eq_sqrt] using h₂.norm
  · simpa only [← l2_sub_norm_eq_sqrt] using tendsto_iff_norm_sub_tendsto_zero.mp h₁
  · simpa only [← l2_sub_norm_eq_sqrt] using tendsto_iff_norm_sub_tendsto_zero.mp h₂

/-- The Schwartz product identity also holds for the L² Fourier
representatives, with the convolution evaluated by the same integral. -/
theorem ae_euclidean_L2_fourier_pairing
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f g : 𝓢(V, ℂ)) :
    ∀ᵐ x ∂(volume : Measure V),
      (𝓕 ((SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g).toLp 2 volume) :
        Lp ℂ 2 (volume : Measure V)) x =
        ∫ y, (𝓕 (f.toLp 2 volume) : Lp ℂ 2 (volume : Measure V)) y *
          (𝓕 (g.toLp 2 volume) : Lp ℂ 2 (volume : Measure V)) (x - y) := by
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g)).coeFn_toLp 2]
    with x hx
  rw [hx, euclidean_fourier_pairing, SchwartzMap.convolution_apply]
  change (∫ y, (𝓕 f) y * (𝓕 g) (x - y)) =
    ∫ y, ((𝓕 f).toLp 2) y * ((𝓕 g).toLp 2) (x - y)
  apply integral_congr_ae
  have hshift := ((volume : Measure V).measurePreserving_sub_left x).quasiMeasurePreserving
  have hG : ∀ᵐ z ∂(volume : Measure V), ((𝓕 g).toLp 2 volume) z = (𝓕 g) z :=
    (𝓕 g).coeFn_toLp 2 volume
  filter_upwards [(𝓕 f).coeFn_toLp 2, hshift.ae hG] with y hy hy'
  rw [hy, hy']

/-- Physical L² convergence of two Schwartz approximations and their
products identifies the Fourier transform of the limiting product. -/
theorem ae_euclidean_fourier_pairing_of_physical_limits
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f g : ℕ → 𝓢(V, ℂ)) {u v tensor : Lp ℂ 2 (volume : Measure V)}
    (hf : Tendsto (fun n => (f n).toLp 2 volume) atTop (𝓝 u))
    (hg : Tendsto (fun n => (g n).toLp 2 volume) atTop (𝓝 v))
    (hproduct : Tendsto (fun n =>
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (f n) (g n)).toLp 2 volume)
      atTop (𝓝 tensor)) :
    ∀ᵐ x ∂(volume : Measure V),
      (𝓕 tensor : Lp ℂ 2 (volume : Measure V)) x =
        ∫ y, (𝓕 u : Lp ℂ 2 (volume : Measure V)) y *
          (𝓕 v : Lp ℂ 2 (volume : Measure V)) (x - y) := by
  let transform : Lp ℂ 2 (volume : Measure V) → Lp ℂ 2 (volume : Measure V) := 𝓕
  have hc : Continuous transform := continuous_fourier
  exact ae_eq_scalarConvolution_of_Lp_limits (volume : Measure V)
    ((hc.tendsto u).comp hf) ((hc.tendsto v).comp hg) ((hc.tendsto tensor).comp hproduct)
    (fun n => ae_euclidean_L2_fourier_pairing (f n) (g n))

/-- Schwartz amplitudes approximate any L² target after applying a
Bessel weight. Approximate the weighted target first and then apply
the reciprocal Bessel weight on Schwartz space. -/
theorem exists_schwartz_weighted_approximation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (r : ℝ) (target : Lp ℂ 2 (volume : Measure V)) :
    ∃ seq : ℕ → 𝓢(V, ℂ), Tendsto (fun n =>
      (SchwartzMap.smulLeftCLM ℂ (fun x : V => (1 + ‖x‖ ^ 2) ^ r) (seq n)).toLp 2 volume)
      atTop (𝓝 target) := by
  let : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let embed : 𝓢(V, ℂ) → Lp ℂ 2 (volume : Measure V) :=
    SchwartzMap.toLpCLM ℝ ℂ 2 volume
  have hdense : DenseRange embed := SchwartzMap.denseRange_toLpCLM (by simp)
  obtain ⟨values, hvalues, hlimit⟩ := mem_closure_iff_seq_limit.mp (hdense target)
  choose approx happ using hvalues
  let unweight := SchwartzMap.smulLeftCLM ℂ (fun x : V => (1 + ‖x‖ ^ 2) ^ (-r))
  refine ⟨fun n => unweight (approx n), ?_⟩
  have hcancel (n : ℕ) :
      SchwartzMap.smulLeftCLM ℂ (fun x : V => (1 + ‖x‖ ^ 2) ^ r) (unweight (approx n)) =
        approx n := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_one_add_norm_sq_rpow V r)]
    dsimp [unweight]
    rw [SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_one_add_norm_sq_rpow V (-r))]
    change (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) *
      ((((1 + ‖x‖ ^ 2) ^ (-r) : ℝ) : ℂ) * (approx n) x) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have heq (n : ℕ) :
      (SchwartzMap.smulLeftCLM ℂ (fun x : V => (1 + ‖x‖ ^ 2) ^ r)
        (unweight (approx n))).toLp 2 volume = values n := by
    rw [hcancel]
    exact happ n
  simpa only [heq] using hlimit

/-- The reciprocal Sobolev weight converts weighted L² control into
Fourier L¹ control. This is the estimate used before Fourier inversion. -/
theorem integral_norm_le_reciprocalWeight {V : Type*} [MeasurableSpace V]
    (μ : Measure V) {weight : V → ℝ} (hw : ∀ x, 0 < weight x) {f : V → ℂ}
    (hinv : MemLp (fun x => (weight x)⁻¹) 2 μ)
    (hweighted : MemLp (fun x => (weight x : ℂ) * f x) 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤
      Real.sqrt (∫ x, ((weight x)⁻¹) ^ 2 ∂μ) *
        Real.sqrt (∫ x, ‖(weight x : ℂ) * f x‖ ^ 2 ∂μ) := by
  let a (x : V) := (weight x)⁻¹
  let b (x : V) := ‖(weight x : ℂ) * f x‖
  have ha (x : V) : 0 ≤ a x := inv_nonneg.mpr (hw x).le
  have hb (x : V) : 0 ≤ b x := norm_nonneg _
  have hab (x : V) : a x * b x = ‖f x‖ := by
    dsimp [a, b]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x).le,
      ← mul_assoc, inv_mul_cancel₀ (hw x).ne', one_mul]
  have hc : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hbLp : MemLp b 2 μ := hweighted.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := a) (g := b) hc
    (Eventually.of_forall ha) (Eventually.of_forall hb)
    (by simpa using hinv) (by simpa using hbLp)
  simpa only [hab, Real.rpow_two, Real.sqrt_eq_rpow] using h

/-- The reciprocal-weight estimate controls the inverse Fourier
transform uniformly in physical space. -/
theorem norm_fourierInv_le_reciprocalWeight {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {weight : V → ℝ} (hw : ∀ x, 0 < weight x) {f : V → ℂ}
    (hinv : MemLp (fun x => (weight x)⁻¹) 2 volume)
    (hweighted : MemLp (fun x => (weight x : ℂ) * f x) 2 volume) (x : V) :
    ‖(𝓕⁻ f : V → ℂ) x‖ ≤
      Real.sqrt (∫ y, ((weight y)⁻¹) ^ 2) *
        Real.sqrt (∫ y, ‖(weight y : ℂ) * f y‖ ^ 2) := by
  rw [Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul] using
    integral_norm_le_reciprocalWeight volume hw hinv hweighted

/-- For the Bessel weight of Sobolev order 2r, the reciprocal is in
L² as soon as the Sobolev order exceeds half the dimension. -/
theorem memLp_besselWeight_inv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {r : ℝ} (hr : (Module.finrank ℝ V : ℝ) < 4 * r) :
    MemLp (fun x : V => ((1 + ‖x‖ ^ 2) ^ r)⁻¹) 2 volume := by
  let reciprocal (x : V) := ((1 + ‖x‖ ^ 2) ^ r)⁻¹
  have hm : Measurable reciprocal := by dsimp [reciprocal]; fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure V)) hr
  have heq (x : V) : reciprocal x ^ (2 : ℕ) = ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(4 * r) / 2) := by
    have hpos : 0 ≤ (1 : ℝ) + ‖x‖ ^ 2 := by positivity
    dsimp [reciprocal]
    rw [← Real.rpow_neg hpos, ← Real.rpow_two, ← Real.rpow_mul hpos]
    congr 1
    ring
  simpa only [heq] using hi

/-- Uniform physical-space control with the actual Bessel weight
of Sobolev order 2r. -/
theorem norm_fourierInv_le_besselWeight {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {r : ℝ} (hr : (Module.finrank ℝ V : ℝ) < 4 * r) {f : V → ℂ}
    (hf : MemLp (fun x => (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) * f x) 2 volume) (x : V) :
    ‖(𝓕⁻ f : V → ℂ) x‖ ≤
      Real.sqrt (∫ y : V, (((1 + ‖y‖ ^ 2) ^ r)⁻¹) ^ 2) *
        Real.sqrt (∫ y : V, ‖(((1 + ‖y‖ ^ 2) ^ r : ℝ) : ℂ) * f y‖ ^ 2) :=
  norm_fourierInv_le_reciprocalWeight (fun _ => by positivity) (memLp_besselWeight_inv hr) hf x

/-- Multiplication by an essentially bounded complex function maps
L² to L² and costs at most the uniform multiplier bound. -/
theorem exists_mul_memLp_norm_le {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {f g : V → ℂ} (hf : MemLp f 2 μ)
    (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) :
    ∃ hp : MemLp (fun x => f x * g x) 2 μ,
      ‖hp.toLp _‖ ≤ C * ‖hf.toLp f‖ := by
  let majorant : V → ℂ := (C : ℂ) • f
  have hm : MemLp majorant 2 μ := hf.const_mul (C : ℂ)
  have hdom : ∀ᵐ x ∂μ, ‖f x * g x‖ ≤ ‖majorant x‖ := by
    filter_upwards [hbound] with x hx
    change ‖f x * g x‖ ≤ ‖(C : ℂ) * f x‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hp := hm.mono (hf.1.mul hg) hdom
  refine ⟨hp, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_toLp]
  calc
    (eLpNorm (fun x => f x * g x) 2 μ).toReal ≤ (eLpNorm majorant 2 μ).toReal :=
      ENNReal.toReal_mono hm.2.ne (eLpNorm_mono_ae hdom)
    _ = C * (eLpNorm f 2 μ).toReal := by
      rw [show eLpNorm majorant 2 μ = ‖(C : ℂ)‖ₑ * eLpNorm f 2 μ from eLpNorm_const_smul _ _ _ _,
        ENNReal.toReal_mul, toReal_enorm, Complex.norm_real, Real.norm_of_nonneg hC]

/-- Products converge in L² if one input converges in L², the
other converges uniformly almost everywhere, and the latter input
sequence has a common essential bound. -/
theorem tendsto_L2_products {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {f g : V → ℂ} {fs gs : ℕ → V → ℂ}
    (hf : MemLp f 2 μ) (hfs : ∀ n, MemLp (fs n) 2 μ)
    (hg : AEStronglyMeasurable g μ) (hgs : ∀ n, AEStronglyMeasurable (gs n) μ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖gs n x‖ ≤ C)
    (hLp : Tendsto (fun n => (hfs n).toLp (fs n)) atTop (𝓝 (hf.toLp f)))
    {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ n, ∀ᵐ x ∂μ, ‖gs n x - g x‖ ≤ ε n) :
    ∃ hp : MemLp (fun x => f x * g x) 2 μ,
      ∃ hps : ∀ n, MemLp (fun x => fs n x * gs n x) 2 μ,
        Tendsto (fun n => (hps n).toLp _) atTop (𝓝 (hp.toLp _)) := by
  have hgbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ C + ε 0 := by
    filter_upwards [hbound 0, hclose 0] with x hx hxe
    have hnorm : ‖g x - gs 0 x‖ ≤ ε 0 := by rwa [norm_sub_rev]
    calc
      ‖g x‖ = ‖(g x - gs 0 x) + gs 0 x‖ := by rw [sub_add_cancel]
      _ ≤ C + ε 0 := (norm_add_le _ _).trans (by linarith)
  obtain ⟨hp, _⟩ := exists_mul_memLp_norm_le hf hg (add_nonneg hC (hε0 0)) hgbound
  have hps (n : ℕ) : MemLp (fun x => fs n x * gs n x) 2 μ :=
    (exists_mul_memLp_norm_le (hfs n) (hgs n) hC (hbound n)).choose
  refine ⟨hp, hps, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have herror (n : ℕ) : ‖(hps n).toLp _ - hp.toLp _‖ ≤
      C * ‖(hfs n).toLp _ - hf.toLp _‖ + ε n * ‖hf.toLp _‖ := by
    let a (x : V) := (fs n x - f x) * gs n x
    let b (x : V) := f x * (gs n x - g x)
    obtain ⟨ha, haNorm⟩ := exists_mul_memLp_norm_le
      ((hfs n).sub hf) (hgs n) hC (hbound n)
    obtain ⟨hb, hbNorm⟩ := exists_mul_memLp_norm_le
      hf ((hgs n).sub hg) (hε0 n) (hclose n)
    have ha' : MemLp a 2 μ := ha
    have hb' : MemLp b 2 μ := hb
    have hdecomp : (fun x => fs n x * gs n x) - (fun x => f x * g x) = a + b := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, a, b]
      ring
    have htoLp : (hps n).toLp _ - hp.toLp _ = ha'.toLp a + hb'.toLp b := by
      rw [← MemLp.toLp_sub, ← MemLp.toLp_add]
      exact MemLp.toLp_congr ((hps n).sub hp) (ha'.add hb') (Filter.Eventually.of_forall (congrFun hdecomp))
    rw [htoLp]
    rw [(hfs n).toLp_sub hf] at haNorm
    exact (norm_add_le _ _).trans (add_le_add haNorm hbNorm)
  refine squeeze_zero (fun _ => norm_nonneg _) herror ?_
  simpa only [mul_zero, zero_mul, add_zero] using
    ((tendsto_const_nhds (x := C)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hLp)).add
      (hε.mul (tendsto_const_nhds (x := ‖hf.toLp f‖)))

/-- Square integrability of the reciprocal and of the weighted
amplitude gives Bochner integrability of the unweighted amplitude. -/
theorem integrable_of_reciprocalWeight {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {weight : V → ℝ} (hw : ∀ x, 0 < weight x) {f : V → ℂ}
    (hf : AEStronglyMeasurable f μ) (hinv : MemLp (fun x => (weight x)⁻¹) 2 μ)
    (hweighted : MemLp (fun x => (weight x : ℂ) * f x) 2 μ) : Integrable f μ := by
  apply (integrable_norm_iff hf).mp
  have heq : (fun x => (weight x)⁻¹) * (fun x => ‖(weight x : ℂ) * f x‖) =
      fun x => ‖f x‖ := by
    funext x
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x).le]
    rw [← mul_assoc, inv_mul_cancel₀ (hw x).ne', one_mul]
  rw [← heq]
  exact hinv.integrable_mul hweighted.norm

/-- At Sobolev orders above half the dimension the inverse Fourier
transform takes weighted L² errors to uniformly bounded errors. -/
theorem norm_fourierInv_sub_le_besselWeight {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {r : ℝ} (hr : (Module.finrank ℝ V : ℝ) < 4 * r) {f g : V → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hfW : MemLp (fun x => (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) * f x) 2 volume)
    (hgW : MemLp (fun x => (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) * g x) 2 volume) (x : V) :
    ‖(𝓕⁻ f : V → ℂ) x - (𝓕⁻ g : V → ℂ) x‖ ≤
      Real.sqrt (∫ y : V, (((1 + ‖y‖ ^ 2) ^ r)⁻¹) ^ 2) *
        Real.sqrt (∫ y : V, ‖(((1 + ‖y‖ ^ 2) ^ r : ℝ) : ℂ) * (f y - g y)‖ ^ 2) := by
  let weight (y : V) : ℝ := (1 + ‖y‖ ^ 2) ^ r
  have hw (y : V) : 0 < weight y := by dsimp [weight]; positivity
  have hinv := memLp_besselWeight_inv hr
  have hfint := integrable_of_reciprocalWeight hw hf hinv hfW
  have hgint := integrable_of_reciprocalWeight hw hg hinv hgW
  let phase (y : V) : ℂ := Complex.exp ((↑(2 * Real.pi * inner ℝ y x) : ℂ) * Complex.I)
  have hphase : Continuous phase := by dsimp [phase]; fun_prop
  have hunit (y : V) : ‖phase y‖ = 1 := by
    simp [phase, Complex.norm_exp, Complex.mul_re]
  have hmul {u : V → ℂ} (hu : Integrable u volume) :
      Integrable (fun y => phase y * u y) volume :=
    hu.norm.mono' (hphase.measurable.aestronglyMeasurable.mul hu.1)
      (Eventually.of_forall fun y => by rw [norm_mul, hunit, one_mul])
  have heq : (𝓕⁻ f : V → ℂ) x - (𝓕⁻ g : V → ℂ) x =
      (𝓕⁻ (fun y => f y - g y) : V → ℂ) x := by
    simp only [Real.fourierInv_eq', smul_eq_mul]
    rw [← integral_sub (hmul hfint) (hmul hgint)]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => (mul_sub (phase y) (f y) (g y)).symm
  have hdiff : MemLp (fun y => (weight y : ℂ) * (f y - g y)) 2 volume := by
    have hh := hfW.sub hgW
    simp only [Pi.sub_apply, mul_sub]
    exact hh
  rw [heq]
  exact norm_fourierInv_le_besselWeight hr hdiff x

/-- A convergent sequence of weighted amplitudes converges in L²
without the weight and has a vanishing uniform inverse Fourier error. -/
theorem besselWeight_approximation_controls
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {r : ℝ} (hr : (Module.finrank ℝ V : ℝ) < 4 * r)
    {f : V → ℂ} {fs : ℕ → V → ℂ}
    (hf : MemLp f 2 volume) (hfs : ∀ n, MemLp (fs n) 2 volume)
    (hfW : MemLp (fun x => (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) * f x) 2 volume)
    (hfsW : ∀ n, MemLp (fun x => (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) * fs n x) 2 volume)
    (hlimit : Tendsto (fun n => (hfsW n).toLp _) atTop (𝓝 (hfW.toLp _))) :
    Tendsto (fun n => (hfs n).toLp _) atTop (𝓝 (hf.toLp _)) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ n x, ‖(𝓕⁻ (fs n) : V → ℂ) x - (𝓕⁻ f : V → ℂ) x‖ ≤ ε n := by
  let w (x : V) : ℝ := (1 + ‖x‖ ^ 2) ^ r
  let weighted (n : ℕ) (x : V) := (w x : ℂ) * fs n x - (w x : ℂ) * f x
  have hw (x : V) : 1 ≤ w x := by
    have hr0 : 0 ≤ r := by
      have hd : 0 ≤ (Module.finrank ℝ V : ℝ) := by positivity
      linarith
    exact Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) hr0
  have hweighted (n : ℕ) : MemLp (weighted n) 2 volume := (hfsW n).sub hfW
  have hweightLp (n : ℕ) : (hweighted n).toLp (weighted n) =
      (hfsW n).toLp _ - hfW.toLp _ := (hfsW n).toLp_sub hfW
  have hsmall : Tendsto (fun n => ‖(hweighted n).toLp (weighted n)‖) atTop (𝓝 0) := by
    simpa only [hweightLp] using tendsto_iff_norm_sub_tendsto_zero.mp hlimit
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) hsmall
    rw [← (hfs n).toLp_sub hf, Lp.norm_toLp, Lp.norm_toLp]
    apply ENNReal.toReal_mono (hweighted n).2.ne (eLpNorm_mono_ae ?_)
    apply Eventually.of_forall
    intro x
    change ‖fs n x - f x‖ ≤ ‖weighted n x‖
    rw [show weighted n x = (w x : ℂ) * (fs n x - f x) from (mul_sub _ _ _).symm,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (hw x))]
    exact le_mul_of_one_le_left (norm_nonneg _) (hw x)
  · let scale := Real.sqrt (∫ y : V, ((w y)⁻¹) ^ 2)
    refine ⟨fun n => scale * ‖(hweighted n).toLp (weighted n)‖,
      fun n => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_, ?_⟩
    · simpa only [mul_zero] using (tendsto_const_nhds (x := scale)).mul hsmall
    · intro n x
      have h := norm_fourierInv_sub_le_besselWeight hr (hfs n).1 hf.1 (hfsW n) hfW x
      have hnorm : ‖(hweighted n).toLp (weighted n)‖ =
          Real.sqrt (∫ y : V, ‖weighted n y‖ ^ 2) := by
        rw [l2_norm_eq_sqrt]
        congr 1
        apply integral_congr_ae
        filter_upwards [(hweighted n).coeFn_toLp] with y hy
        rw [hy]
      change _ ≤ scale * ‖(hweighted n).toLp (weighted n)‖
      rw [hnorm]
      simpa only [scale, weighted, w, mul_sub] using h

/-- For weighted Schwartz approximations, the pointwise inverse transform
of the limit agrees with the inverse in L². The same scalar errors
give uniform bounds for the physical Schwartz approximations. -/
theorem inverseFourier_weighted_schwartz_limits
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {r : ℝ} (hr : (Module.finrank ℝ V : ℝ) < 4 * r)
    {f : V → ℂ} (hf : MemLp f 2 volume) (fs : ℕ → 𝓢(V, ℂ))
    (hfW : MemLp (fun x => (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) * f x) 2 volume)
    (hfsW : ∀ n, MemLp (fun x => (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) * fs n x) 2 volume)
    (hlimit : Tendsto (fun n => (hfsW n).toLp _) atTop (𝓝 (hfW.toLp _))) :
    let physical : Lp ℂ 2 (volume : Measure V) := 𝓕⁻ (hf.toLp f)
    Tendsto (fun n => (𝓕⁻ (fs n)).toLp 2 volume) atTop (𝓝 physical) ∧
      (∀ᵐ x ∂(volume : Measure V), physical x = (𝓕⁻ f : V → ℂ) x) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ n x, ‖(𝓕⁻ (fs n)) x - (𝓕⁻ f : V → ℂ) x‖ ≤ ε n := by
  let : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let physical : Lp ℂ 2 (volume : Measure V) := 𝓕⁻ (hf.toLp f)
  obtain ⟨hLp, ε, hε0, hε, hbound⟩ :=
    besselWeight_approximation_controls hr hf (fun n => (fs n).memLp 2 volume) hfW hfsW hlimit
  have hc : Continuous (𝓕⁻ : Lp ℂ 2 (volume : Measure V) → Lp ℂ 2 (volume : Measure V)) :=
    continuous_fourierInv
  have hLp' : Tendsto (fun n => (fs n).toLp 2 volume) atTop (𝓝 (hf.toLp f)) := hLp
  have hphysical : Tendsto (fun n => (𝓕⁻ (fs n)).toLp 2 volume) atTop (𝓝 physical) := by
    simpa only [Function.comp_def, SchwartzMap.toLp_fourierInv_eq] using
      (hc.tendsto (hf.toLp f)).comp hLp'
  have hseq (x : V) :
      Tendsto (fun n => (𝓕⁻ (fs n)) x) atTop (𝓝 ((𝓕⁻ f : V → ℂ) x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hε
    exact (SchwartzMap.fourierInv_coe (fs n)).symm ▸ hbound n x
  obtain ⟨subseq, hmono, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hphysical).exists_seq_tendsto_ae
  refine ⟨hphysical, ?_, ε, hε0, hε, fun n x => ?_⟩
  · have hreps : ∀ᵐ x ∂(volume : Measure V), ∀ n,
        ((𝓕⁻ (fs n)).toLp 2 volume) x = (𝓕⁻ (fs n)) x :=
      ae_all_iff.mpr fun n => (𝓕⁻ (fs n)).coeFn_toLp 2 volume
    filter_upwards [hae, hreps] with x hx hrep
    have hphys : Tendsto (fun n => (𝓕⁻ (fs (subseq n))) x) atTop (𝓝 (physical x)) := by
      simpa only [hrep] using hx
    exact tendsto_nhds_unique hphys ((hseq x).comp hmono.tendsto_atTop)
  · exact (SchwartzMap.fourierInv_coe (fs n)).symm ▸ hbound n x

/-- Every Euclidean L² amplitude with Bessel regularity above half
the dimension admits physical Schwartz approximations that converge
both in L² and uniformly almost everywhere. -/
theorem exists_physical_schwartz_approximation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {r : ℝ} (hr : (Module.finrank ℝ V : ℝ) < 4 * r)
    {f : V → ℂ} (hf : MemLp f 2 volume)
    (hfW : MemLp (fun x => (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) * f x) 2 volume) :
    let physical : Lp ℂ 2 (volume : Measure V) := 𝓕⁻ (hf.toLp f)
    ∃ seq : ℕ → 𝓢(V, ℂ), Tendsto (fun n => (seq n).toLp 2 volume) atTop (𝓝 physical) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ n, ∀ᵐ x ∂(volume : Measure V), ‖seq n x - physical x‖ ≤ ε n := by
  let weighted (g : V → ℂ) (x : V) := (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) * g x
  let physical : Lp ℂ 2 (volume : Measure V) := 𝓕⁻ (hf.toLp f)
  obtain ⟨fs, hfs⟩ := exists_schwartz_weighted_approximation r (hfW.toLp (weighted f))
  let weightedSchwartz (n : ℕ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x : V => (1 + ‖x‖ ^ 2) ^ r) (fs n)
  have heq (n : ℕ) : (weightedSchwartz n : V → ℂ) = weighted (fs n) := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow V r)]
    rfl
  have hfsW (n : ℕ) : MemLp (weighted (fs n)) 2 volume :=
    heq n ▸ (weightedSchwartz n).memLp 2 volume
  have ht (n : ℕ) : (hfsW n).toLp (weighted (fs n)) = (weightedSchwartz n).toLp 2 volume :=
    MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun (heq n).symm))
  have hlimit : Tendsto (fun n => (hfsW n).toLp (weighted (fs n))) atTop (𝓝 (hfW.toLp _)) := by
    simpa only [ht] using hfs
  obtain ⟨hphysical, hcoe, ε, hε0, hε, hbound⟩ :=
    inverseFourier_weighted_schwartz_limits hr hf fs hfW hfsW hlimit
  refine ⟨fun n => 𝓕⁻ (fs n), hphysical, ε, hε0, hε, fun n => ?_⟩
  filter_upwards [hcoe] with x hx
  change ‖(𝓕⁻ (fs n)) x - physical x‖ ≤ ε n
  exact hx.symm ▸ hbound n x

/-- Above the Sobolev embedding threshold, the physical product of
the two inverse transforms lies in L² and has the Fourier convolution
of their amplitudes. Both product convergence and density are internal
to the proof. -/
theorem euclidean_fourier_product_of_bessel
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {r : ℝ} (hr : (Module.finrank ℝ V : ℝ) < 4 * r)
    {f g : V → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfW : MemLp (fun x => (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) * f x) 2 volume)
    (hgW : MemLp (fun x => (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) * g x) 2 volume) :
    let u : Lp ℂ 2 (volume : Measure V) := 𝓕⁻ (hf.toLp f)
    let v : Lp ℂ 2 (volume : Measure V) := 𝓕⁻ (hg.toLp g)
    ∃ hp : MemLp (fun x => u x * v x) 2 volume,
      ∀ᵐ x ∂(volume : Measure V),
        (𝓕 (hp.toLp _) : Lp ℂ 2 (volume : Measure V)) x =
          ∫ y, f y * g (x - y) := by
  let u : Lp ℂ 2 (volume : Measure V) := 𝓕⁻ (hf.toLp f)
  let v : Lp ℂ 2 (volume : Measure V) := 𝓕⁻ (hg.toLp g)
  obtain ⟨fs, hfs, _⟩ := exists_physical_schwartz_approximation hr hf hfW
  obtain ⟨gs, hgs, ε, hε0, hε, hclose⟩ := exists_physical_schwartz_approximation hr hg hgW
  obtain ⟨M, hM⟩ := hε.bddAbove_range
  have hM0 : 0 ≤ M := (hε0 0).trans (hM ⟨0, rfl⟩)
  let C := ‖(gs 0).toBoundedContinuousFunction‖ + ε 0 + M
  have hC : 0 ≤ C := add_nonneg (add_nonneg (norm_nonneg _) (hε0 0)) hM0
  have hbound (n : ℕ) : ∀ᵐ x ∂(volume : Measure V), ‖gs n x‖ ≤ C := by
    filter_upwards [hclose n, hclose 0] with x hn h0
    have hg0 : ‖gs 0 x‖ ≤ ‖(gs 0).toBoundedContinuousFunction‖ :=
      (gs 0).toBoundedContinuousFunction.norm_coe_le_norm x
    have hv : ‖v x‖ ≤ ‖(gs 0).toBoundedContinuousFunction‖ + ε 0 := by
      have hh : ‖v x - gs 0 x‖ ≤ ε 0 := by rwa [norm_sub_rev]
      calc
        ‖v x‖ = ‖(v x - gs 0 x) + gs 0 x‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    calc
      ‖gs n x‖ = ‖(gs n x - v x) + v x‖ := by rw [sub_add_cancel]
      _ ≤ C := (norm_add_le _ _).trans
        (by dsimp [C]; linarith [hM (show ε n ∈ Set.range ε from ⟨n, rfl⟩)])
  have hfsu : Tendsto (fun n => (fs n).toLp 2 volume) atTop
      (𝓝 ((Lp.memLp u).toLp u)) := by rwa [Lp.toLp_coeFn]
  obtain ⟨hp, _, hprod⟩ := tendsto_L2_products (Lp.memLp u)
    (fun n => (fs n).memLp 2 volume) (Lp.aestronglyMeasurable v)
    (fun n => (gs n).continuous.measurable.aestronglyMeasurable)
    hC hbound hfsu hε0 hε hclose
  have ht : Tendsto (fun n =>
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (fs n) (gs n)).toLp 2 volume)
      atTop (𝓝 (hp.toLp _)) := hprod
  have hformula := ae_euclidean_fourier_pairing_of_physical_limits fs gs hfs hgs ht
  have hu : (𝓕 u : Lp ℂ 2 (volume : Measure V)) = hf.toLp f := fourier_fourierInv_eq _
  have hv : (𝓕 v : Lp ℂ 2 (volume : Measure V)) = hg.toLp g := fourier_fourierInv_eq _
  rw [hu, hv] at hformula
  refine ⟨hp, ?_⟩
  filter_upwards [hformula] with x hx
  rw [hx]
  apply integral_congr_ae
  have hshift := ((volume : Measure V).measurePreserving_sub_left x).quasiMeasurePreserving
  have hG : ∀ᵐ y ∂(volume : Measure V), (hg.toLp g) y = g y := hg.coeFn_toLp
  filter_upwards [hf.coeFn_toLp, hshift.ae hG] with y hy hy'
  rw [hy, hy']

/-- The derivative of the positive-time heat multiplier gains one spatial
order with the integrable time singularity needed by the mild equation. -/
theorem heat_derivative_multiplier_le {a r : ℝ} (ha : 0 < a) :
    r * Real.exp (-(a * r ^ 2)) ≤ (Real.sqrt a)⁻¹ := by
  let x := Real.sqrt a * r
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hx : x ^ 2 = a * r ^ 2 := by
    dsimp [x]
    rw [mul_pow, Real.sq_sqrt ha.le]
  have hlin : x ≤ Real.exp (x ^ 2) := by
    have hexp := Real.add_one_le_exp (x ^ 2)
    nlinarith [sq_nonneg (x - 1 / 2)]
  have he : x * Real.exp (-(x ^ 2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).2 hlin
  rw [hx] at he
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hs).2
  calc
    _ = x * Real.exp (-(a * r ^ 2)) := by dsimp [x]; ring
    _ ≤ 1 := he

/-- Heat evolution of a Fourier divergence maps weighted L² back into
weighted L². The input and divergence are already multiplied by the same
Sobolev weight, which commutes with the heat multiplier. -/
theorem memLp_heat_of_fourier_divergence {V E F : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure V} {a : ℝ} (ha : 0 < a) {f : V → E} {divergence : V → F}
    (hf : MemLp f 2 μ) (hd : AEStronglyMeasurable divergence μ)
    (hdiv : ∀ᵐ x ∂μ, ‖divergence x‖ ≤ ‖x‖ * ‖f x‖) :
    let evolved (x : V) := Real.exp (-(a * ‖x‖ ^ 2)) • divergence x
    MemLp evolved 2 μ ∧
      eLpNorm evolved 2 μ ≤ ENNReal.ofReal ((Real.sqrt a)⁻¹) * eLpNorm f 2 μ := by
  dsimp only
  let c := (Real.sqrt a)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have he : Continuous (fun x : V => Real.exp (-(a * ‖x‖ ^ 2))) :=
    Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)
  have hbound : ∀ᵐ x ∂μ,
      ‖Real.exp (-(a * ‖x‖ ^ 2)) • divergence x‖ ≤ c * ‖f x‖ := by
    filter_upwards [hdiv] with x hx
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (-(a * ‖x‖ ^ 2)) * (‖x‖ * ‖f x‖) :=
        mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
      _ = (‖x‖ * Real.exp (-(a * ‖x‖ ^ 2))) * ‖f x‖ := by ring
      _ ≤ c * ‖f x‖ := mul_le_mul_of_nonneg_right (heat_derivative_multiplier_le ha) (norm_nonneg _)
  refine ⟨?_, eLpNorm_le_mul_eLpNorm_of_ae_le_mul hbound 2⟩
  apply (hf.const_smul c).of_le (he.aestronglyMeasurable.smul hd)
  filter_upwards [hbound] with x hx
  change _ ≤ ‖c • f x‖
  rwa [norm_smul, Real.norm_of_nonneg hc]

/-- The positive-time heat bound is integrable up to the Duhamel endpoint
and its time integral grows as the square root of the interval length. -/
theorem inverseSqrt_heatKernel_timeIntegral {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => (Real.sqrt (a * (t - s)))⁻¹) volume 0 t ∧
      (∫ s in 0..t, (Real.sqrt (a * (t - s)))⁻¹) = 2 * Real.sqrt t / Real.sqrt a := by
  let c := (Real.sqrt a)⁻¹
  have heq (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      c * (t - s) ^ (-(1 / 2) : ℝ) = (Real.sqrt (a * (t - s)))⁻¹ := by
    rw [Real.sqrt_mul ha.le, mul_inv, Real.rpow_neg (sub_nonneg.mpr hs.2), ← Real.sqrt_eq_rpow]
  have hi : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hj := (hi.const_mul c).comp_sub_left t
  rw [sub_zero, sub_self] at hj
  refine ⟨hj.symm.congr (fun s hs => heq s ?_), ?_⟩
  · rw [Set.uIoc_of_le ht] at hs
    exact Set.Ioc_subset_Icc_self hs
  calc
    _ = ∫ s in 0..t, c * (t - s) ^ (-(1 / 2) : ℝ) := by
      exact intervalIntegral.integral_congr (a := 0) (b := t) (fun s hs =>
        (heq s (by simpa only [Set.uIcc_of_le ht] using hs)).symm)
    _ = ∫ s in 0..t, c * s ^ (-(1 / 2) : ℝ) := by
      rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => c * s ^ (-(1 / 2) : ℝ)) t,
        sub_self, sub_zero]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
      norm_num [c, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      ring

/-- A measurable Duhamel integrand bounded by the heat kernel has a
Bochner integral with the expected square-root time bound. -/
theorem heatDuhamel_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a t M : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hM : 0 ≤ M) {f : ℝ → E}
    (hm : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 t)))
    (hb : ∀ s ∈ Set.Ioo 0 t, ‖f s‖ ≤ M * (Real.sqrt (a * (t - s)))⁻¹) :
    IntervalIntegrable f volume 0 t ∧
      ‖∫ s in 0..t, f s‖ ≤ M * (2 * Real.sqrt t / Real.sqrt a) := by
  let g (s : ℝ) := M * (Real.sqrt (a * (t - s)))⁻¹
  have hgn (s : ℝ) : 0 ≤ g s := mul_nonneg hM (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hk := inverseSqrt_heatKernel_timeIntegral ha ht
  have hgi : IntervalIntegrable g volume 0 t := hk.1.const_mul M
  have hb' : (fun s => ‖f s‖) ≤ᵐ[volume.restrict (Set.Icc 0 t)] g := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hb s hs
  have hi : IntervalIntegrable f volume 0 t := by
    apply hgi.mono_fun
    · simpa only [Set.uIoc_of_le ht] using hm
    · rw [Set.uIoc_of_le ht]
      filter_upwards [hb'.filter_mono (ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))]
        with s hs
      simpa only [Real.norm_of_nonneg (hgn s)] using hs
  refine ⟨hi, (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_⟩
  have hle := intervalIntegral.integral_mono_ae_restrict ht hi.norm hgi hb'
  unfold g at hle
  rwa [intervalIntegral.integral_const_mul, hk.2] at hle

/-- The nonnegative-time heat multipliers are strongly continuous on L²,
including at zero. Clamping time extends the operators constantly to
negative times and gives a two-sided continuity statement. -/
theorem tendsto_heat_L2 {V E : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure V} {f : V → E} (hf : MemLp f 2 μ) (t₀ : ℝ) :
    let heat (t : ℝ) (x : V) := Real.exp (-(max t 0 * ‖x‖ ^ 2)) • f x
    Tendsto (fun t => eLpNorm (fun x => heat t x - heat t₀ x) 2 μ) (𝓝 t₀) (𝓝 0) := by
  dsimp only
  let multiplier (t : ℝ) (x : V) := Real.exp (-(max t 0 * ‖x‖ ^ 2))
  let diff (t : ℝ) (x : V) := multiplier t x • f x - multiplier t₀ x • f x
  have hmult (t : ℝ) (x : V) : multiplier t x ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_max_right _ _) (sq_nonneg _)))
  have hmeas (t : ℝ) : AEStronglyMeasurable (diff t) μ := by
    have hc (s : ℝ) : Continuous (multiplier s) :=
      Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)
    exact ((hc t).aestronglyMeasurable.smul hf.aestronglyMeasurable).sub
      ((hc t₀).aestronglyMeasurable.smul hf.aestronglyMeasurable)
  have hb (t : ℝ) (x : V) : ‖diff t x‖ ≤ 2 * ‖f x‖ := by
    apply (norm_sub_le _ _).trans
    have hn (s : ℝ) : 0 ≤ multiplier s x := (Real.exp_pos _).le
    simp only [norm_smul, Real.norm_of_nonneg (hn t), Real.norm_of_nonneg (hn t₀)]
    have h₁ := mul_le_mul_of_nonneg_right (hmult t x) (norm_nonneg (f x))
    have h₂ := mul_le_mul_of_nonneg_right (hmult t₀ x) (norm_nonneg (f x))
    simp only [one_mul] at h₁ h₂
    linarith
  have hmem (t : ℝ) : MemLp (diff t) 2 μ := by
    apply (hf.const_smul (2 : ℝ)).of_le (hmeas t)
    filter_upwards with x
    change ‖diff t x‖ ≤ ‖(2 : ℝ) • f x‖
    simpa only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using hb t x
  have hint : Tendsto (fun t => ∫ x, ‖diff t x‖ ^ 2 ∂μ) (𝓝 t₀) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 t₀)
      (F := fun t x => ‖diff t x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun x => 4 * ‖f x‖ ^ 2)
      (Eventually.of_forall fun t => (hmeas t).norm.pow 2) ?_ ?_ ?_
    · simpa only [integral_zero] using h
    · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hh := pow_le_pow_left₀ (norm_nonneg _) (hb t x) 2
        nlinarith
    · exact (hf.integrable_norm_pow (p := 2) (by norm_num)).const_mul 4
    · exact Eventually.of_forall fun x => by
        have hc : Continuous (fun t => diff t x) :=
          ((Real.continuous_exp.comp (((continuous_id.max continuous_const).mul continuous_const).neg)).smul
            continuous_const).sub continuous_const
        have h := (hc.norm.pow 2).continuousAt (x := t₀)
        change Tendsto (fun t => ‖diff t x‖ ^ 2) (𝓝 t₀) (𝓝 (‖diff t₀ x‖ ^ 2)) at h
        simpa [diff] using h
  have heq (t : ℝ) : eLpNorm (diff t) 2 μ =
      (ENNReal.ofReal (∫ x, ‖diff t x‖ ^ 2 ∂μ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num
    have hi := (hmem t).integrable_norm_pow (p := 2) (by norm_num)
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  change Tendsto (fun t => eLpNorm (diff t) 2 μ) (𝓝 t₀) (𝓝 0)
  simp_rw [heq]
  have h := (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint)
  simpa [Function.comp_def] using h

/-- The nonnegative-time heat multiplier is a contraction in the weighted
Fourier norm when applied after multiplication by the Sobolev weight. -/
theorem memLp_heat_multiplier {V E : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure V} {f : V → E} (hf : MemLp f 2 μ) {t : ℝ} (ht : 0 ≤ t) :
    let evolved (x : V) := Real.exp (-(t * ‖x‖ ^ 2)) • f x
    MemLp evolved 2 μ ∧ eLpNorm evolved 2 μ ≤ eLpNorm f 2 μ := by
  dsimp only
  have hc : Continuous (fun x : V => Real.exp (-(t * ‖x‖ ^ 2))) :=
    Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)
  have hb : ∀ᵐ x ∂μ, ‖Real.exp (-(t * ‖x‖ ^ 2)) • f x‖ ≤ ‖f x‖ := by
    filter_upwards with x
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (sq_nonneg _))))
  exact ⟨hf.of_le (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable) hb,
    eLpNorm_mono_ae hb⟩

/-- The heat evolution defines a continuous L² path with the given initial
datum and a uniform contraction bound. -/
theorem exists_continuous_heat_L2 {V E : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure V} {f : V → E} (hf : MemLp f 2 μ) :
    ∃ U : ℝ → Lp E 2 μ, Continuous U ∧ U 0 = hf.toLp f ∧
      ∀ t : ℝ, ‖U t‖ₑ ≤ eLpNorm f 2 μ ∧
        (U t : V → E) =ᵐ[μ] fun x => Real.exp (-(max t 0 * ‖x‖ ^ 2)) • f x := by
  let heat (t : ℝ) (x : V) := Real.exp (-(max t 0 * ‖x‖ ^ 2)) • f x
  have hm (t : ℝ) : MemLp (heat t) 2 μ := (memLp_heat_multiplier hf (le_max_right t 0)).1
  let U (t : ℝ) := (hm t).toLp (heat t)
  refine ⟨U, ?_, ?_, fun t => ⟨?_, (hm t).coeFn_toLp⟩⟩
  · apply continuous_iff_continuousAt.mpr
    intro t₀
    apply EMetric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_heat_L2 hf t₀).eventually (eventually_lt_nhds hε)] with t ht
    change edist ((hm t).toLp (heat t)) ((hm t₀).toLp (heat t₀)) < ε
    rw [Lp.edist_toLp_toLp]
    exact ht
  · apply MemLp.toLp_congr
    exact Eventually.of_forall fun x => by simp [heat]
  · change ‖(hm t).toLp (heat t)‖ₑ ≤ eLpNorm f 2 μ
    rw [Lp.enorm_toLp]
    exact (memLp_heat_multiplier hf (le_max_right t 0)).2

/-- The Euclidean Leray symbol written as a measurable coefficient formula.
At zero frequency it is the identity. -/
noncomputable def euclideanLeray {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (frequency v : E) : E :=
  v - (inner ℂ frequency v / ((‖frequency‖ ^ 2 : ℝ) : ℂ)) • frequency

theorem euclideanLeray_eq_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (frequency v : E) :
    euclideanLeray frequency v = (Submodule.span ℂ {frequency})ᗮ.starProjection v := by
  unfold euclideanLeray
  have hp : (Submodule.span ℂ {frequency}).starProjection v =
      (inner ℂ frequency v / ((‖frequency‖ ^ 2 : ℝ) : ℂ)) • frequency :=
    Submodule.starProjection_singleton ℂ (v := frequency) v
  rw [← hp, sub_eq_iff_eq_add, add_comm]
  exact ((Submodule.span ℂ {frequency}).starProjection_add_starProjection_orthogonal v).symm

/-- Applying the Leray symbol to an already weighted Fourier field preserves
its weighted L² class and contracts its norm. -/
theorem memLp_euclideanLeray {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure X} {frequency f : X → E}
    (hfrequency : AEStronglyMeasurable frequency μ) (hf : MemLp f 2 μ) :
    MemLp (fun x => euclideanLeray (frequency x) (f x)) 2 μ ∧
      eLpNorm (fun x => euclideanLeray (frequency x) (f x)) 2 μ ≤ eLpNorm f 2 μ := by
  have hd : AEStronglyMeasurable (fun x => ((‖frequency x‖ ^ 2 : ℝ) : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hfrequency.norm.pow 2)
  have hquot : AEStronglyMeasurable
      (fun x => inner ℂ (frequency x) (f x) / ((‖frequency x‖ ^ 2 : ℝ) : ℂ)) μ :=
    ((hfrequency.inner hf.aestronglyMeasurable).aemeasurable.div hd.aemeasurable).aestronglyMeasurable
  have hc : AEStronglyMeasurable (fun x => euclideanLeray (frequency x) (f x)) μ :=
    hf.aestronglyMeasurable.sub
      (hquot.smul hfrequency)
  have hb : ∀ᵐ x ∂μ, ‖euclideanLeray (frequency x) (f x)‖ ≤ ‖f x‖ := by
    filter_upwards with x
    rw [euclideanLeray_eq_starProjection]
    exact (Submodule.span ℂ {frequency x})ᗮ.norm_starProjection_apply_le _
  exact ⟨hf.of_le hc hb, eLpNorm_mono_ae hb⟩

/-- Projection and multiplication by a scalar heat symbol commute. -/
theorem euclideanLeray_real_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (frequency v : E) (r : ℝ) :
    euclideanLeray frequency ((r : ℂ) • v) = (r : ℂ) • euclideanLeray frequency v := by
  simp only [euclideanLeray_eq_starProjection, map_smul]

/-- The projected heat-divergence term in the Euclidean mild equation is
square integrable. The Leray projection does not enlarge the heat estimate. -/
theorem memLp_heat_of_projected_fourier_divergence {V E F : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    {μ : Measure V} {a : ℝ} (ha : 0 < a) {f : V → E} {divergence frequency : V → F}
    (hf : MemLp f 2 μ) (hd : AEStronglyMeasurable divergence μ)
    (hfrequency : AEStronglyMeasurable frequency μ)
    (hdiv : ∀ᵐ x ∂μ, ‖divergence x‖ ≤ ‖x‖ * ‖f x‖) :
    let evolved (x : V) := Real.exp (-(a * ‖x‖ ^ 2)) • euclideanLeray (frequency x) (divergence x)
    MemLp evolved 2 μ ∧
      eLpNorm evolved 2 μ ≤ ENNReal.ofReal ((Real.sqrt a)⁻¹) * eLpNorm f 2 μ := by
  dsimp only
  have hheat := memLp_heat_of_fourier_divergence ha hf hd hdiv
  have hproj := memLp_euclideanLeray hfrequency hheat.1
  have heq : (fun x => euclideanLeray (frequency x)
      (Real.exp (-(a * ‖x‖ ^ 2)) • divergence x)) = fun x =>
        Real.exp (-(a * ‖x‖ ^ 2)) • euclideanLeray (frequency x) (divergence x) := by
    funext x
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact
      euclideanLeray_real_smul (frequency x) (divergence x) (Real.exp (-(a * ‖x‖ ^ 2)))
  rw [heq] at hproj
  exact ⟨hproj.1, hproj.2.trans hheat.2⟩

/-- The weighted, heated Leray divergence of a bilinear Fourier convolution
is in L² with the inverse-square-root heat bound. The frequency is embedded
isometrically as a real vector in the complex velocity space. -/
theorem memLp_heat_bilinear_fourier_divergence {V E : Type*}
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure V) [SFinite μ] [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    [μ.IsAddRightInvariant] {frequency f g : V → E}
    (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    (hf : Measurable f) (hg : Measurable g)
    (hf₁ : Integrable f μ) (hg₁ : Integrable g μ) (hf₂ : MemLp f 2 μ) (hg₂ : MemLp g 2 μ) (m : ℕ)
    (hwf : MemLp (fun x => (1 + ‖x‖) ^ m * ‖f x‖) 2 μ)
    (hwg : MemLp (fun x => (1 + ‖x‖) ^ m * ‖g x‖) 2 μ) {a : ℝ} (ha : 0 < a) :
    let w (x : V) := (1 + ‖x‖) ^ m
    let amplitude (x : V) := w x * ∫ y, ‖f y‖ * ‖g (x - y)‖ ∂μ
    let divergence (x : V) := w x • (∫ y, inner ℂ (frequency x) (f y) • g (x - y) ∂μ)
    let evolved (x : V) := Real.exp (-(a * ‖x‖ ^ 2)) • euclideanLeray (frequency x) (divergence x)
    MemLp evolved 2 μ ∧
      eLpNorm evolved 2 μ ≤ ENNReal.ofReal ((Real.sqrt a)⁻¹) * eLpNorm amplitude 2 μ := by
  dsimp only
  let w (x : V) := (1 + ‖x‖) ^ m
  let amplitude (x : V) := w x * ∫ y, ‖f y‖ * ‖g (x - y)‖ ∂μ
  let Q (x : V) := ∫ y, inner ℂ (frequency x) (f y) • g (x - y) ∂μ
  have hw₀ (x : V) : 0 ≤ w x := by dsimp [w]; positivity
  have hprod (x : V) := integrable_convolutionAmplitude μ hf₂ hg₂ x
  have hAmp : MemLp amplitude 2 μ :=
    memLp_weighted_convolution_pair μ hf.norm hg.norm (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) hf₁.norm hg₁.norm m hwf hwg hprod
  have hq : StronglyMeasurable Q := by
    apply StronglyMeasurable.integral_prod_right
    have hi : Measurable (fun z : V × V => inner ℂ (frequency z.1) (f z.2)) :=
      (continuous_inner (𝕜 := ℂ)).measurable.comp
        ((hfreq.comp measurable_fst).prodMk (hf.comp measurable_snd))
    have hj : Measurable (fun z : V × V => g (z.1 - z.2)) :=
      hg.comp (measurable_fst.sub measurable_snd)
    exact (hi.smul hj).stronglyMeasurable
  have hdiv : AEStronglyMeasurable (fun x => w x • Q x) μ :=
    (by fun_prop : Continuous w).aestronglyMeasurable.smul hq.aestronglyMeasurable
  apply memLp_heat_of_projected_fourier_divergence ha hAmp hdiv hfreq.aestronglyMeasurable
  filter_upwards with x
  have hb : ‖Q x‖ ≤ ‖x‖ * (∫ y, ‖f y‖ * ‖g (x - y)‖ ∂μ) := by
    unfold Q
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((hprod x).const_mul _) (Eventually.of_forall fun y => ?_)
    change ‖inner ℂ (frequency x) (f y) • g (x - y)‖ ≤ ‖x‖ * (‖f y‖ * ‖g (x - y)‖)
    rw [norm_smul, ← hnorm x, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg (hw₀ x)]
  have hn : 0 ≤ amplitude x := mul_nonneg (hw₀ x)
    (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [Real.norm_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_left hb (hw₀ x)).trans_eq (by unfold amplitude; ring)

theorem memLp_heat_quadratic_fourier_divergence {V E : Type*}
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure V) [SFinite μ] [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    [μ.IsAddRightInvariant] {frequency f : V → E}
    (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    (hf : Measurable f) (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) (m : ℕ)
    (hw : MemLp (fun x => (1 + ‖x‖) ^ m * ‖f x‖) 2 μ) {a : ℝ} (ha : 0 < a) :
    let w (x : V) := (1 + ‖x‖) ^ m
    let amplitude (x : V) := w x * ∫ y, ‖f y‖ * ‖f (x - y)‖ ∂μ
    let divergence (x : V) := w x • (∫ y, inner ℂ (frequency x) (f y) • f (x - y) ∂μ)
    let evolved (x : V) := Real.exp (-(a * ‖x‖ ^ 2)) • euclideanLeray (frequency x) (divergence x)
    MemLp evolved 2 μ ∧
      eLpNorm evolved 2 μ ≤ ENNReal.ofReal ((Real.sqrt a)⁻¹) * eLpNorm amplitude 2 μ :=
  memLp_heat_bilinear_fourier_divergence μ hfreq hnorm hf hf hf₁ hf₁ hf₂ hf₂ m hw hw ha

/-- The projected heat-divergence bound in terms of the two input norms. -/
theorem eLpNorm_heat_bilinear_fourier_divergence_le {V E : Type*}
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure V) [SFinite μ] [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    [μ.IsAddRightInvariant] {frequency f g : V → E}
    (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    (hf : Measurable f) (hg : Measurable g)
    (hf₁ : Integrable f μ) (hg₁ : Integrable g μ) (hf₂ : MemLp f 2 μ) (hg₂ : MemLp g 2 μ)
    (m : ℕ) {a : ℝ} (ha : 0 < a) :
    let w (x : V) := (1 + ‖x‖) ^ m
    let fw (x : V) := w x • f x
    let gw (x : V) := w x • g x
    let divergence (x : V) := w x • (∫ y, inner ℂ (frequency x) (f y) • g (x - y) ∂μ)
    let evolved (x : V) := Real.exp (-(a * ‖x‖ ^ 2)) • euclideanLeray (frequency x) (divergence x)
    MemLp fw 2 μ → MemLp gw 2 μ →
      MemLp evolved 2 μ ∧ eLpNorm evolved 2 μ ≤
        ENNReal.ofReal ((Real.sqrt a)⁻¹) * (ENNReal.ofReal ((2 : ℝ) ^ m) * 2) *
          (eLpNorm g 1 μ * eLpNorm fw 2 μ + eLpNorm f 1 μ * eLpNorm gw 2 μ) := by
  dsimp only
  intro hwf hwg
  let w (x : V) := (1 + ‖x‖) ^ m
  have hw (x : V) : 0 ≤ w x := by dsimp [w]; positivity
  have hnorm_eq (v : V → E) : (fun x => ‖w x • v x‖) = fun x => w x * ‖v x‖ := by
    funext x
    rw [norm_smul, Real.norm_of_nonneg (hw x)]
  have hwf' := hwf.norm
  have hwg' := hwg.norm
  change MemLp (fun x => ‖w x • f x‖) 2 μ at hwf'
  change MemLp (fun x => ‖w x • g x‖) 2 μ at hwg'
  rw [hnorm_eq] at hwf' hwg'
  have H := memLp_heat_bilinear_fourier_divergence μ hfreq hnorm hf hg hf₁ hg₁ hf₂ hg₂
    m hwf' hwg' ha
  refine ⟨H.1, H.2.trans ?_⟩
  have hc := eLpNorm_weighted_convolution_pair_le μ hf.norm hg.norm (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) m (integrable_convolutionAmplitude μ hf₂ hg₂)
  dsimp only at hc
  rw [← hnorm_eq f, ← hnorm_eq g] at hc
  simp only [eLpNorm_norm] at hc
  rw [mul_assoc]
  gcongr

/-- The weighted L² norm controls the unweighted L¹ norm by Hölder. -/
theorem memLp_one_of_weighted_L2 {V E : Type*} [MeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure V}
    {w : V → ℝ} (hw : ∀ x, 0 < w x) {f : V → E}
    (hi : MemLp (fun x => (w x)⁻¹) 2 μ)
    (hf : MemLp (fun x => w x • f x) 2 μ) :
    MemLp f 1 μ ∧ eLpNorm f 1 μ ≤ eLpNorm (fun x => (w x)⁻¹) 2 μ *
      eLpNorm (fun x => w x • f x) 2 μ := by
  letI : ENNReal.HolderTriple 2 2 1 := by
    have h : Real.HolderTriple 2 2 1 := by constructor <;> norm_num
    simpa using h.ennrealOfReal
  have heq : (fun x => (w x)⁻¹ • (w x • f x)) = f := by
    funext x
    rw [smul_smul, inv_mul_cancel₀ (hw x).ne', one_smul]
  have hnorm := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    hf.aestronglyMeasurable hi.aestronglyMeasurable
  change eLpNorm (fun x => (w x)⁻¹ • (w x • f x)) 1 μ ≤ _ at hnorm
  rw [heq] at hnorm
  have hm := hi.aestronglyMeasurable.smul hf.aestronglyMeasurable
  change AEStronglyMeasurable (fun x => (w x)⁻¹ • (w x • f x)) μ at hm
  rw [heq] at hm
  exact ⟨⟨hm, hnorm.trans_lt (ENNReal.mul_lt_top hi.2 hf.2)⟩, hnorm⟩

/-- The reciprocal of the polynomial Sobolev weight is square integrable
above half the dimension. -/
theorem memLp_polynomialWeight_inv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) :
    MemLp (fun x : V => ((1 + ‖x‖) ^ m)⁻¹) 2 volume := by
  have hdim : (Module.finrank ℝ V : ℝ) < 4 * ((m : ℝ) / 2) := by
    have h := (show (Module.finrank ℝ V : ℝ) < (2 : ℝ) * (m : ℝ) by exact_mod_cast hm)
    linarith
  apply (memLp_besselWeight_inv hdim).of_le (by fun_prop)
  filter_upwards with x
  have hbase : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  have hpow := Real.rpow_le_rpow (by positivity) hbase (show 0 ≤ (m : ℝ) / 2 by positivity)
  rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul (by positivity)] at hpow
  rw [show (↑(2 : ℕ) : ℝ) * ((m : ℝ) / 2) = m by push_cast; ring, Real.rpow_natCast] at hpow
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) hpow

/-- Above half the dimension the projected heat-divergence is bounded
bilinearly by the two weighted L² norms alone. -/
theorem eLpNorm_heat_bilinear_of_weighted_L2 {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {frequency f g : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    (hf : Measurable f) (hg : Measurable g)
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {a : ℝ} (ha : 0 < a) :
    let w (x : V) := (1 + ‖x‖) ^ m
    let fw (x : V) := w x • f x
    let gw (x : V) := w x • g x
    let evolved (x : V) := Real.exp (-(a * ‖x‖ ^ 2)) • euclideanLeray (frequency x)
      (w x • (∫ y, inner ℂ (frequency x) (f y) • g (x - y)))
    MemLp fw 2 volume → MemLp gw 2 volume →
      MemLp evolved 2 volume ∧ eLpNorm evolved 2 volume ≤
        ENNReal.ofReal ((Real.sqrt a)⁻¹) * (ENNReal.ofReal ((2 : ℝ) ^ m) * 2) *
          (2 * eLpNorm (fun x => (w x)⁻¹) 2 volume * eLpNorm fw 2 volume * eLpNorm gw 2 volume) := by
  dsimp only
  intro hwf hwg
  let w (x : V) := (1 + ‖x‖) ^ m
  have hw (x : V) : 0 < w x := by dsimp [w]; positivity
  have hi := memLp_polynomialWeight_inv hm
  have hf₁ := memLp_one_of_weighted_L2 hw hi hwf
  have hg₁ := memLp_one_of_weighted_L2 hw hi hwg
  have hL2 (v : V → E) (hv : Measurable v) (hwv : MemLp (fun x => w x • v x) 2 volume) :
      MemLp v 2 volume := by
    apply hwv.of_le hv.aestronglyMeasurable
    filter_upwards with x
    rw [norm_smul, Real.norm_of_nonneg (hw x).le]
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
  have he := eLpNorm_heat_bilinear_fourier_divergence_le volume hfreq hnorm hf hg
    (memLp_one_iff_integrable.mp hf₁.1) (memLp_one_iff_integrable.mp hg₁.1)
    (hL2 f hf hwf) (hL2 g hg hwg) m ha hwf hwg
  refine ⟨he.1, he.2.trans ?_⟩
  have hpair := add_le_add
    (by gcongr; exact hg₁.2 : eLpNorm g 1 volume * eLpNorm (fun x => w x • f x) 2 volume ≤
      (eLpNorm (fun x => (w x)⁻¹) 2 volume * eLpNorm (fun x => w x • g x) 2 volume) *
        eLpNorm (fun x => w x • f x) 2 volume)
    (by gcongr; exact hf₁.2 : eLpNorm f 1 volume * eLpNorm (fun x => w x • g x) 2 volume ≤
      (eLpNorm (fun x => (w x)⁻¹) 2 volume * eLpNorm (fun x => w x • f x) 2 volume) *
        eLpNorm (fun x => w x • g x) 2 volume)
  gcongr
  exact hpair.trans_eq (by ring)

/-- A bilinear Duhamel map with sufficiently small operator bound admits a
unique mild fixed point in the ball of radius twice the initial bound. -/
theorem existsUnique_mild_fixedPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (B : E →L[ℝ] E →L[ℝ] E) (free : E) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hfree : ‖free‖ ≤ M) (hB : ∀ u v, ‖B u v‖ ≤ c * ‖u‖ * ‖v‖)
    (hsmall : 4 * c * M ≤ 1 / 2) :
    ∃! u : E, ‖u‖ ≤ 2 * M ∧ u = free + B u u := by
  let S := Metric.closedBall (0 : E) (2 * M)
  have hnorm (u : E) : u ∈ S ↔ ‖u‖ ≤ 2 * M := by
    simp [S, Metric.mem_closedBall, dist_eq_norm]
  have hmap (u : S) : free + B u u ∈ S := by
    apply (hnorm _).2
    have hu := (hnorm u).1 u.property
    have hq : ‖B u u‖ ≤ (4 * c * M) * M := by
      calc
        _ ≤ c * ‖(u : E)‖ * ‖(u : E)‖ := hB _ _
        _ ≤ c * (2 * M) * (2 * M) := by gcongr
        _ = _ := by ring
    exact (norm_add_le _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right hsmall hM])
  let step (u : S) : S := ⟨free + B u u, hmap u⟩
  have hlip (u v : S) : dist (step u) (step v) ≤ (1 / 2 : ℝ) * dist u v := by
    change dist (free + B u u) (free + B v v) ≤ (1 / 2 : ℝ) * dist (u : E) v
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
    have hsplit : B u u - B v v = B (u - v) u + B v (u - v) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]
      abel
    rw [hsplit]
    have hu := (hnorm u).1 u.property
    have hv := (hnorm v).1 v.property
    calc
      _ ≤ ‖B (u - v) u‖ + ‖B v (u - v)‖ := norm_add_le _ _
      _ ≤ c * ‖(u : E) - v‖ * (2 * M) + c * (2 * M) * ‖(u : E) - v‖ := by
        apply add_le_add
        · exact (hB _ _).trans (by gcongr)
        · exact (hB _ _).trans (by gcongr)
      _ = (4 * c * M) * ‖(u : E) - v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  letI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  let initial : S := ⟨0, (hnorm 0).2 (by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM)⟩
  have hcontract : ContractingWith (1 / 2 : NNReal) step :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul (by simpa using hlip)⟩
  obtain ⟨u, hu, _, _⟩ := hcontract.exists_fixedPoint initial (by finiteness)
  have hfix : (u : E) = free + B u u := (congrArg Subtype.val hu).symm
  refine ⟨u, ⟨(hnorm u).1 u.property, hfix⟩, ?_⟩
  intro v hv
  let v' : S := ⟨v, (hnorm v).2 hv.1⟩
  have hvfix : Function.IsFixedPt step v' := Subtype.ext hv.2.symm
  have h := hlip v' u
  change dist (step v') (step u) ≤ _ at h
  rw [hvfix.eq, hu.eq] at h
  have hdist : dist v' u = 0 := by linarith [dist_nonneg (x := v') (y := u)]
  exact congrArg Subtype.val (dist_eq_zero.mp hdist)

/-- A time-integral with a moving upper endpoint is continuous when the
integrand varies continuously away from the endpoint and has a common
integrable majorant in the integration variable. -/
theorem continuousOn_duhamel_timeIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ}
    {F : ℝ → ℝ → E} {bound : ℝ → ℝ}
    (hbound : IntegrableOn bound (Set.Ioc 0 T) volume)
    (hbound₀ : ∀ s ∈ Set.Ioc 0 T, 0 ≤ bound s)
    (hmeas : ∀ t ∈ Set.Icc 0 T, AEStronglyMeasurable (F t) (volume.restrict (Set.Ioc 0 T)))
    (hle : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Ioc 0 t, ‖F t s‖ ≤ bound s)
    (hcont : ∀ s ∈ Set.Ioc 0 T, ContinuousOn (fun t => F t s) (Set.Icc 0 T)) :
    ContinuousOn (fun t => ∫ s in 0..t, F t s) (Set.Icc 0 T) := by
  intro t ht
  let μ := volume.restrict (Set.Ioc 0 T)
  let G (r : ℝ) : ℝ → E := (Set.Ioc 0 r).indicator (F r)
  have heq (r : ℝ) (hr : r ∈ Set.Icc 0 T) :
      (∫ s, G r s ∂μ) = ∫ s in 0..r, F r s := by
    rw [intervalIntegral.integral_of_le hr.1]
    unfold G μ
    have hsub : Set.Ioc 0 r ⊆ Set.Ioc 0 T := fun _ hx => ⟨hx.1, hx.2.trans hr.2⟩
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub]
  have hD : Tendsto (fun r => ∫ s, G r s ∂μ) (𝓝[Set.Icc 0 T] t)
      (𝓝 (∫ s, G t s ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := G) (f := G t)
      bound ?_ ?_ hbound ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hmeas r hr).indicator measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      by_cases hsr : s ∈ Set.Ioc 0 r
      · simpa only [G, Set.indicator_of_mem hsr] using hle r hr s hsr
      · simpa only [G, Set.indicator_of_notMem hsr, norm_zero] using hbound₀ s hs
    · have hne : ∀ᵐ s ∂μ, s ≠ t := μ.ae_ne t
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with s hs hst
      rcases lt_or_gt_of_ne hst with hst | hts
      · have he : (fun r => G r s) =ᶠ[𝓝[Set.Icc 0 T] t] fun r => F r s := by
          filter_upwards [(eventually_gt_nhds hst).filter_mono nhdsWithin_le_nhds] with r hr
          have hmem : s ∈ Set.Ioc 0 r := ⟨hs.1, hr.le⟩
          exact Set.indicator_of_mem hmem _
        have hmem : s ∈ Set.Ioc 0 t := ⟨hs.1, hst.le⟩
        rw [show G t s = F t s from Set.indicator_of_mem hmem _]
        exact ((hcont s hs) t ht).congr' he.symm
      · have he : (fun r => G r s) =ᶠ[𝓝[Set.Icc 0 T] t] fun _ => 0 := by
          filter_upwards [(eventually_lt_nhds hts).filter_mono nhdsWithin_le_nhds] with r hr
          exact Set.indicator_of_notMem (fun hm => (not_le_of_gt hr) hm.2) _
        rw [show G t s = 0 from Set.indicator_of_notMem (fun hm => (not_le_of_gt hts) hm.2) _]
        exact tendsto_const_nhds.congr' he.symm
  change Tendsto (fun r => ∫ s in 0..r, F r s) (𝓝[Set.Icc 0 T] t)
    (𝓝 (∫ s in 0..t, F t s))
  rw [← heq t ht]
  apply hD.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact heq r hr

/-- A positive-time bilinear heat family with inverse-square-root smoothing
gives a continuous Duhamel path and a uniform short-time bilinear bound. -/
theorem continuousOn_bilinear_heatDuhamel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a T C M N : ℝ} (ha : 0 < a)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (K : ℝ → E →L[ℝ] E →L[ℝ] E)
    (hK : ContinuousOn K (Set.Ioi 0))
    (hKnorm : ∀ s > 0, ∀ x y, ‖K s x y‖ ≤ C * ‖x‖ * ‖y‖ * (Real.sqrt (a * s))⁻¹)
    {u v : ℝ → E} (hu : Continuous u) (hv : Continuous v)
    (huM : ∀ s ∈ Set.Icc 0 T, ‖u s‖ ≤ M) (hvN : ∀ s ∈ Set.Icc 0 T, ‖v s‖ ≤ N) :
    let D (t : ℝ) := ∫ s in 0..t, K (t - s) (u s) (v s)
    ContinuousOn D (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T, ‖D t‖ ≤ (C * M * N) * (2 * Real.sqrt t / Real.sqrt a) := by
  dsimp only
  constructor
  · by_cases hT : 0 ≤ T
    · let F (t s : ℝ) := K s (u (t - s)) (v (t - s))
      have heq (t : ℝ) : (∫ s in 0..t, F t s) = ∫ s in 0..t, K (t - s) (u s) (v s) := by
        have h := intervalIntegral.integral_comp_sub_left (fun s => K (t - s) (u s) (v s))
          (a := 0) (b := t) t
        simpa [F] using h
      simp_rw [← heq]
      let b (s : ℝ) := (C * M * N) * (Real.sqrt (a * s))⁻¹
      have hb : IntegrableOn b (Set.Ioc 0 T) volume := by
        have h := ((inverseSqrt_heatKernel_timeIntegral ha hT).1.comp_sub_left T).symm
        have hi : IntervalIntegrable (fun s => (Real.sqrt (a * s))⁻¹) volume 0 T := by
          simpa using h
        exact (hi.const_mul _).1
      apply continuousOn_duhamel_timeIntegral hb
      · intro s _
        exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      · intro t _
        have htime : Continuous (fun s : ℝ => t - s) := continuous_const.sub continuous_id
        exact (((hK.mono (fun _ hs => hs.1)).clm_apply (hu.comp htime).continuousOn).clm_apply
          (hv.comp htime).continuousOn).aestronglyMeasurable measurableSet_Ioc
      · intro t ht s hs
        have hs' : t - s ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩
        exact (hKnorm s hs.1 _ _).trans (by
          change _ ≤ (C * M * N) * (Real.sqrt (a * s))⁻¹
          gcongr
          · exact huM _ hs'
          · exact hvN _ hs')
      · intro s _
        exact ((continuous_const.clm_apply (hu.comp (continuous_id.sub continuous_const))).clm_apply
          (hv.comp (continuous_id.sub continuous_const))).continuousOn
    · intro t ht
      exact False.elim (hT (ht.1.trans ht.2))
  · intro t ht
    let F (s : ℝ) := K (t - s) (u s) (v s)
    have hm : AEStronglyMeasurable F (volume.restrict (Set.Ioc 0 t)) := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      have hKt : ContinuousOn (fun s => K (t - s)) (Set.Ioo 0 t) :=
        hK.comp (continuous_const.sub continuous_id).continuousOn
          (fun _ hs => sub_pos.mpr hs.2)
      exact ((hKt.clm_apply hu.continuousOn).clm_apply hv.continuousOn).aestronglyMeasurable
        measurableSet_Ioo
    refine (heatDuhamel_norm_le ha ht.1 (by positivity) hm ?_).2
    intro s hs
    have hs' : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    exact (hKnorm (t - s) (sub_pos.mpr hs.2) _ _).trans (by
      gcongr
      · exact huM _ hs'
      · exact hvN _ hs')

/-- Away from time zero the heat-divergence symbol is uniformly Lipschitz
in time, with a bound independent of the output frequency. -/
theorem heat_derivative_multiplier_time_lipschitz {r a s t : ℝ} (hr : 0 ≤ r)
    (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t) :
    ‖r * Real.exp (-(s * r ^ 2)) - r * Real.exp (-(t * r ^ 2))‖ ≤
      ((a / 2)⁻¹ * (Real.sqrt (a / 2))⁻¹) * ‖s - t‖ := by
  let k (τ : ℝ) := r * Real.exp (-(τ * r ^ 2))
  let C := (a / 2)⁻¹ * (Real.sqrt (a / 2))⁻¹
  have ha₂ : 0 < a / 2 := by linarith
  have hsq : r ^ 2 * Real.exp (-(a / 2 * r ^ 2)) ≤ (a / 2)⁻¹ := by
    have hexp : a / 2 * r ^ 2 ≤ Real.exp (a / 2 * r ^ 2) := by
      linarith [Real.add_one_le_exp (a / 2 * r ^ 2)]
    have hb : (a / 2 * r ^ 2) * Real.exp (-(a / 2 * r ^ 2)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).2 hexp
    rw [inv_eq_one_div, le_div_iff₀ ha₂]
    calc
      _ = (a / 2 * r ^ 2) * Real.exp (-(a / 2 * r ^ 2)) := by ring
      _ ≤ 1 := hb
  change ‖k s - k t‖ ≤ C * ‖s - t‖
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun τ => r * (Real.exp (-(τ * r ^ 2)) * -(r ^ 2))) ?_ ?_ (convex_Ici a) ht hs
  · intro τ _
    have hd := ((hasDerivAt_id τ).mul_const (r ^ 2)).neg.exp.const_mul r
    simpa [k] using hd.hasDerivWithinAt (s := Set.Ici a)
  · intro τ hτ
    have hτ' : a ≤ τ := hτ
    have he : Real.exp (-(τ * r ^ 2)) ≤ Real.exp (-(a * r ^ 2)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hτ' (sq_nonneg _)))
    rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hr,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ r * (Real.exp (-(a * r ^ 2)) * r ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (sq_nonneg _)) hr
      _ = (r ^ 2 * Real.exp (-(a / 2 * r ^ 2))) *
          (r * Real.exp (-(a / 2 * r ^ 2))) := by
        rw [show -(a * r ^ 2) = -(a / 2 * r ^ 2) + -(a / 2 * r ^ 2) by ring, Real.exp_add]
        ring
      _ ≤ C := mul_le_mul hsq (heat_derivative_multiplier_le ha₂) (by positivity) (by positivity)

/-- The spatial smoothing operator varies Lipschitz-continuously in the
weighted L² norm on every interval bounded away from zero. -/
theorem eLpNorm_heat_projected_divergence_sub_le {V E F : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
    {μ : Measure V} {frequency divergence : V → F} {f : V → E}
    (hdiv : ∀ᵐ x ∂μ, ‖divergence x‖ ≤ ‖x‖ * ‖f x‖)
    {a s t : ℝ} (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t) :
    let evolved (τ : ℝ) (x : V) :=
      Real.exp (-(τ * ‖x‖ ^ 2)) • euclideanLeray (frequency x) (divergence x)
    eLpNorm (fun x => evolved s x - evolved t x) 2 μ ≤
      ENNReal.ofReal (((a / 2)⁻¹ * (Real.sqrt (a / 2))⁻¹) * ‖s - t‖) * eLpNorm f 2 μ := by
  dsimp only
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
  filter_upwards [hdiv] with x hx
  let z := euclideanLeray (frequency x) (divergence x)
  let d := Real.exp (-(s * ‖x‖ ^ 2)) - Real.exp (-(t * ‖x‖ ^ 2))
  have hz : ‖z‖ ≤ ‖divergence x‖ := by
    unfold z
    rw [euclideanLeray_eq_starProjection]
    exact (Submodule.span ℂ {frequency x})ᗮ.norm_starProjection_apply_le _
  change ‖Real.exp (-(s * ‖x‖ ^ 2)) • z - Real.exp (-(t * ‖x‖ ^ 2)) • z‖ ≤ _
  rw [← sub_smul, norm_smul]
  change ‖d‖ * ‖z‖ ≤ _
  calc
    _ ≤ ‖d‖ * (‖x‖ * ‖f x‖) := mul_le_mul_of_nonneg_left (hz.trans hx) (norm_nonneg _)
    _ = ‖‖x‖ * d‖ * ‖f x‖ := by
      rw [norm_mul, Real.norm_of_nonneg (norm_nonneg x)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold d
      rw [mul_sub]
      exact heat_derivative_multiplier_time_lipschitz (norm_nonneg x) ha hs ht

/-- The output-frequency contraction of the Fourier tensor convolution. -/
noncomputable def euclideanFourierDivergence {V E : Type*}
    [MeasurableSpace V] [Sub V] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (μ : Measure V) (frequency f g : V → E) (x : V) : E :=
  ∫ y, inner ℂ (frequency x) (f y) • g (x - y) ∂μ


private theorem norm_divergence_le_of_integrable_fiber {V E : Type*}
    [MeasurableSpace V] [AddGroup V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    (frequency : V → E) {f g : V → E} (x : V)
    (hi : Integrable (fun y => ‖f y‖ * ‖g (x-y)‖) μ) :
    ‖euclideanFourierDivergence μ frequency f g x‖ ≤
      ‖frequency x‖ * (∫ y, ‖f y‖ * ‖g (x - y)‖ ∂μ) := by
  unfold euclideanFourierDivergence
  calc
    _ ≤ ∫ y, ‖inner ℂ (frequency x) (f y) • g (x - y)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖frequency x‖ * (‖f y‖ * ‖g (x - y)‖) ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hi.const_mul _) (Eventually.of_forall fun y => ?_)
      change ‖inner ℂ (frequency x) (f y) • g (x - y)‖ ≤ ‖frequency x‖ * (‖f y‖ * ‖g (x - y)‖)
      rw [norm_smul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

/-- The Fourier divergence contributes one output-frequency factor. -/
theorem norm_euclideanFourierDivergence_le_convolution {V E : Type*}
    [MeasurableSpace V] [AddGroup V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    (frequency : V → E) {f g : V → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (x : V) :
    ‖euclideanFourierDivergence μ frequency f g x‖ ≤
      ‖frequency x‖ * (∫ y, ‖f y‖ * ‖g (x - y)‖ ∂μ) := by
  exact norm_divergence_le_of_integrable_fiber μ frequency x (integrable_convolutionAmplitude μ hf hg x)

private theorem convolution_amplitude_le_L2 {V E : Type*}
    [MeasurableSpace V] [AddGroup V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    {f g : V → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (x : V) :
    (∫ y, ‖f y‖ * ‖g (x - y)‖ ∂μ) ≤
      Real.sqrt (∫ y, ‖f y‖ ^ 2 ∂μ) * Real.sqrt (∫ y, ‖g y‖ ^ 2 ∂μ) := by
  have hshift := μ.measurePreserving_sub_left x
  have hc : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f)
    (g := fun y => g (x - y)) hc (by simpa using hf)
    (by simpa [Function.comp_def] using hg.comp_measurePreserving hshift)
  have heq : (∫ y, ‖g (x - y)‖ ^ (2 : ℕ) ∂μ) = ∫ y, ‖g y‖ ^ (2 : ℕ) ∂μ :=
    hshift.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding (fun y => ‖g y‖ ^ 2)
  norm_num [Real.rpow_two, ← Real.sqrt_eq_rpow, heq] at hholder
  exact hholder

/-- The unprojected frequency contraction is uniformly controlled by the
two L² norms after dividing out its single output-frequency factor. -/
theorem norm_euclideanFourierDivergence_le_L2 {V E : Type*}
    [MeasurableSpace V] [AddGroup V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    (frequency : V → E) {f g : V → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (x : V) :
    ‖euclideanFourierDivergence μ frequency f g x‖ ≤ ‖frequency x‖ *
      (Real.sqrt (∫ y, ‖f y‖ ^ 2 ∂μ) * Real.sqrt (∫ y, ‖g y‖ ^ 2 ∂μ)) := by
  have hpair := convolution_amplitude_le_L2 μ hf hg x
  exact (norm_euclideanFourierDivergence_le_convolution μ frequency hf hg x).trans
    (mul_le_mul_of_nonneg_left hpair (norm_nonneg _))

/-- The Leray projection preserves the frequency-weighted convolution bound. -/
theorem norm_projectedFourierDivergence_le_convolution {V E : Type*}
    [MeasurableSpace V] [AddGroup V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    (frequency : V → E) {f g : V → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (x : V) :
    ‖euclideanLeray (frequency x) (euclideanFourierDivergence μ frequency f g x)‖ ≤
      ‖frequency x‖ * (∫ y, ‖f y‖ * ‖g (x - y)‖ ∂μ) := by
  rw [euclideanLeray_eq_starProjection]
  refine ((Submodule.span ℂ {frequency x})ᗮ.norm_starProjection_apply_le _).trans ?_
  exact norm_euclideanFourierDivergence_le_convolution μ frequency hf hg x

/-- The reciprocal frequency cancels the projected divergence factor,
uniformly at arbitrarily small nonzero frequencies. -/
theorem norm_projectedFourierDivergence_div_frequency_le {V E : Type*}
    [MeasurableSpace V] [AddGroup V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    (frequency : V → E) {f g : V → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (x : V) :
    ‖euclideanLeray (frequency x) (euclideanFourierDivergence μ frequency f g x)‖ / ‖frequency x‖ ≤
      Real.sqrt (∫ y, ‖f y‖ ^ 2 ∂μ) * Real.sqrt (∫ y, ‖g y‖ ^ 2 ∂μ) := by
  by_cases hx : frequency x = 0
  · simp [hx, mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  · apply (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr
    rw [mul_comm _ ‖frequency x‖, euclideanLeray_eq_starProjection]
    exact ((Submodule.span ℂ {frequency x})ᗮ.norm_starProjection_apply_le _).trans
      (norm_euclideanFourierDivergence_le_L2 μ frequency hf hg x)

/-- Changing either input on a null set leaves every convolution fiber
unchanged. This is the representative-independence needed for L² inputs. -/
theorem euclideanFourierDivergence_congr {V E : Type*}
    [MeasurableSpace V] [AddGroup V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    (frequency : V → E) {f f' g g' : V → E} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    euclideanFourierDivergence μ frequency f g =
      euclideanFourierDivergence μ frequency f' g' := by
  funext x
  apply integral_congr_ae
  have hshift : (fun y => g (x - y)) =ᵐ[μ] fun y => g' (x - y) :=
    (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hg
  filter_upwards [hf, hshift] with y hy hy'
  rw [hy, hy']


/-- Each Euclidean Fourier tensor divergence fiber is Bochner integrable for
two L² inputs. -/
theorem integrable_euclideanFourierDivergence_fiber {V E : Type*}
    [MeasurableSpace V] [AddGroup V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    (frequency : V → E) {f g : V → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (x : V) :
    Integrable (fun y => inner ℂ (frequency x) (f y) • g (x - y)) μ := by
  have hshift := hg.comp_measurePreserving (μ.measurePreserving_sub_left x)
  have hi : AEStronglyMeasurable (fun y => inner ℂ (frequency x) (f y)) μ :=
    aestronglyMeasurable_const.inner hf.aestronglyMeasurable
  apply ((integrable_convolutionAmplitude μ hf hg x).const_mul ‖frequency x‖).mono'
    (hi.smul hshift.aestronglyMeasurable)
  filter_upwards with y
  change ‖inner ℂ (frequency x) (f y) • g (x - y)‖ ≤
    ‖frequency x‖ * (‖f y‖ * ‖g (x - y)‖)
  rw [norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)


theorem euclideanFourierDivergence_add_left {V E : Type*}
    [MeasurableSpace V] [AddGroup V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant] (frequency : V → E)
    {f f' g : V → E} (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ) (hg : MemLp g 2 μ) :
    euclideanFourierDivergence μ frequency (f + f') g =
      euclideanFourierDivergence μ frequency f g + euclideanFourierDivergence μ frequency f' g := by
  funext x
  simp only [euclideanFourierDivergence, Pi.add_apply, inner_add_right, add_smul]
  exact integral_add (integrable_euclideanFourierDivergence_fiber μ frequency hf hg x)
    (integrable_euclideanFourierDivergence_fiber μ frequency hf' hg x)

theorem euclideanFourierDivergence_add_right {V E : Type*}
    [MeasurableSpace V] [AddGroup V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant] (frequency : V → E)
    {f g g' : V → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hg' : MemLp g' 2 μ) :
    euclideanFourierDivergence μ frequency f (g + g') =
      euclideanFourierDivergence μ frequency f g + euclideanFourierDivergence μ frequency f g' := by
  funext x
  simp only [euclideanFourierDivergence, Pi.add_apply, smul_add]
  exact integral_add (integrable_euclideanFourierDivergence_fiber μ frequency hf hg x)
    (integrable_euclideanFourierDivergence_fiber μ frequency hf hg' x)

theorem euclideanFourierDivergence_smul_left {V E : Type*}
    [MeasurableSpace V] [Sub V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (μ : Measure V) (frequency f g : V → E) (r : ℝ) :
    euclideanFourierDivergence μ frequency (r • f) g =
      r • euclideanFourierDivergence μ frequency f g := by
  funext x
  simp only [euclideanFourierDivergence, Pi.smul_apply]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r, RCLike.real_smul_eq_coe_smul (K := ℂ) r,
    inner_smul_right, mul_smul]

theorem euclideanFourierDivergence_smul_right {V E : Type*}
    [MeasurableSpace V] [Sub V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (μ : Measure V) (frequency f g : V → E) (r : ℝ) :
    euclideanFourierDivergence μ frequency f (r • g) =
      r • euclideanFourierDivergence μ frequency f g := by
  funext x
  simp only [euclideanFourierDivergence, Pi.smul_apply]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r, RCLike.real_smul_eq_coe_smul (K := ℂ) r,
    ← mul_smul, ← mul_smul, mul_comm]

/-- The positive-time projected convolution acts on weighted Fourier L²
classes, represented as L² after multiplication by the weight. -/
theorem existsUnique_heat_bilinear_L2 {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {a : ℝ} (ha : 0 < a)
    (U W : Lp E 2 (volume : Measure V)) :
    let w (x : V) := (1 + ‖x‖) ^ m
    let f (x : V) := (w x)⁻¹ • U x
    let g (x : V) := (w x)⁻¹ • W x
    ∃! Z : Lp E 2 (volume : Measure V),
      ((Z : V → E) =ᵐ[volume] fun x => Real.exp (-(a * ‖x‖ ^ 2)) •
        euclideanLeray (frequency x) (w x • euclideanFourierDivergence volume frequency f g x)) ∧
      ‖Z‖ₑ ≤ ENNReal.ofReal ((Real.sqrt a)⁻¹) * (ENNReal.ofReal ((2 : ℝ) ^ m) * 2) *
        (2 * eLpNorm (fun x => (w x)⁻¹) 2 volume * ‖U‖ₑ * ‖W‖ₑ) := by
  dsimp only
  let w (x : V) := (1 + ‖x‖) ^ m
  let f (x : V) := (w x)⁻¹ • U x
  let g (x : V) := (w x)⁻¹ • W x
  have hw (x : V) : 0 < w x := by dsimp [w]; positivity
  have hwInv : Measurable (fun x => (w x)⁻¹) := by dsimp [w]; fun_prop
  have hf : Measurable f := hwInv.smul (Lp.stronglyMeasurable U).measurable
  have hg : Measurable g := hwInv.smul (Lp.stronglyMeasurable W).measurable
  have hw_cancel (Y : Lp E 2 (volume : Measure V)) :
      (fun x => w x • ((w x)⁻¹ • Y x)) = (Y : V → E) := by
    funext x
    rw [smul_smul, mul_inv_cancel₀ (hw x).ne', one_smul]
  have hweighted (Y : Lp E 2 (volume : Measure V)) :
      MemLp (fun x => w x • ((w x)⁻¹ • Y x)) 2 volume := by
    rw [hw_cancel]
    exact Lp.memLp Y
  have h := eLpNorm_heat_bilinear_of_weighted_L2 hfreq hnorm hf hg hm ha
    (hweighted U) (hweighted W)
  refine ⟨h.1.toLp _, ⟨h.1.coeFn_toLp, ?_⟩, ?_⟩
  · rw [Lp.enorm_toLp]
    have hn := h.2
    change eLpNorm _ 2 volume ≤ ENNReal.ofReal ((Real.sqrt a)⁻¹) *
      (ENNReal.ofReal ((2 : ℝ) ^ m) * 2) *
      (2 * eLpNorm (fun x => (w x)⁻¹) 2 volume *
        eLpNorm (fun x => w x • ((w x)⁻¹ • U x)) 2 volume *
        eLpNorm (fun x => w x • ((w x)⁻¹ • W x)) 2 volume) at hn
    rw [hw_cancel U, hw_cancel W, ← Lp.enorm_def U, ← Lp.enorm_def W] at hn
    exact hn
  · intro Z hZ
    exact Lp.ext (hZ.1.trans h.1.coeFn_toLp.symm)

/-- For each positive time the Fourier formula defines a bounded bilinear
operator on the weighted L² space. -/
theorem exists_heat_bilinearCLM {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {a : ℝ} (ha : 0 < a) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1 + ‖x‖) ^ m
    let unweight (U : H) (x : V) := (w x)⁻¹ • U x
    ∃ B : H →L[ℝ] H →L[ℝ] H, ∀ U W,
      ((B U W : V → E) =ᵐ[volume] fun x => Real.exp (-(a * ‖x‖ ^ 2)) •
        euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (unweight U) (unweight W) x)) ∧
      ‖B U W‖ ≤ ((Real.sqrt a)⁻¹ * ((2 : ℝ) ^ m * 2) *
        (2 * (eLpNorm (fun x => (w x)⁻¹) 2 volume).toReal)) * ‖U‖ * ‖W‖ := by
  dsimp only
  let H := Lp E 2 (volume : Measure V)
  let w (x : V) := (1 + ‖x‖) ^ m
  let unweight (U : H) (x : V) := (w x)⁻¹ • U x
  let project (x : V) (z : E) := Real.exp (-(a * ‖x‖ ^ 2)) • euclideanLeray (frequency x) (w x • z)
  have he (U W : H) := existsUnique_heat_bilinear_L2 hfreq hnorm hm ha U W
  let B (U W : H) : H := (he U W).exists.choose
  have hB (U W : H) : (B U W : V → E) =ᵐ[volume] fun x =>
      project x (euclideanFourierDivergence volume frequency (unweight U) (unweight W) x) :=
    (he U W).exists.choose_spec.1
  have hnormB (U W : H) : ‖B U W‖ ≤
      ((Real.sqrt a)⁻¹ * ((2 : ℝ) ^ m * 2) *
        (2 * (eLpNorm (fun x => (w x)⁻¹) 2 volume).toReal)) * ‖U‖ * ‖W‖ := by
    have hh := (he U W).exists.choose_spec.2
    dsimp only at hh
    have hi := (memLp_polynomialWeight_inv (V := V) hm).2.ne
    have hfin : ENNReal.ofReal ((Real.sqrt a)⁻¹) * (ENNReal.ofReal ((2 : ℝ) ^ m) * 2) *
        (2 * eLpNorm (fun x => (w x)⁻¹) 2 volume * ‖U‖ₑ * ‖W‖ₑ) ≠ ⊤ := by
      finiteness
    have hn := ENNReal.toReal_mono hfin hh
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (Real.sqrt a)⁻¹),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 : ℝ) ^ m), ENNReal.toReal_ofNat,
      toReal_enorm] at hn
    convert hn using 1 <;> ring
  have hu (U : H) : MemLp (unweight U) 2 volume := by
    have hw (x : V) : 1 ≤ w x := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
    have hmeas : Measurable (fun x => (w x)⁻¹) := by dsimp [w]; fun_prop
    apply (Lp.memLp U).of_le (hmeas.aestronglyMeasurable.smul (Lp.memLp U).aestronglyMeasurable)
    filter_upwards with x
    change ‖(w x)⁻¹ • U x‖ ≤ ‖U x‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hw x)))]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hw x))
  have hu_add (U W : H) : unweight (U + W) =ᵐ[volume] unweight U + unweight W := by
    filter_upwards [Lp.coeFn_add U W] with x hx
    change (w x)⁻¹ • (U + W) x = (w x)⁻¹ • U x + (w x)⁻¹ • W x
    rw [hx, Pi.add_apply, smul_add]
  have hu_smul (r : ℝ) (U : H) : unweight (r • U) =ᵐ[volume] r • unweight U := by
    filter_upwards [Lp.coeFn_smul r U] with x hx
    change (w x)⁻¹ • (r • U) x = r • ((w x)⁻¹ • U x)
    rw [hx, Pi.smul_apply, smul_comm]
  have hp_add (x : V) (y z : E) : project x (y + z) = project x y + project x z := by
    simp only [project, euclideanLeray_eq_starProjection, smul_add, map_add]
  have hp_smul (x : V) (r : ℝ) (z : E) : project x (r • z) = r • project x z := by
    unfold project
    rw [smul_comm (w x) r, euclideanLeray_eq_starProjection, euclideanLeray_eq_starProjection,
      RCLike.real_smul_eq_coe_smul (K := ℂ) r, map_smul,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ) r, smul_comm]
  have addL (U U' W : H) : B (U + U') W = B U W + B U' W := by
    apply Lp.ext
    filter_upwards [hB (U + U') W, hB U W, hB U' W, Lp.coeFn_add (B U W) (B U' W)]
      with x h h₁ h₂ h₃
    rw [h, h₃, Pi.add_apply, h₁, h₂,
      euclideanFourierDivergence_congr volume frequency (hu_add U U') EventuallyEq.rfl,
      euclideanFourierDivergence_add_left volume frequency (hu U) (hu U') (hu W), Pi.add_apply, hp_add]
  have addR (U W W' : H) : B U (W + W') = B U W + B U W' := by
    apply Lp.ext
    filter_upwards [hB U (W + W'), hB U W, hB U W', Lp.coeFn_add (B U W) (B U W')]
      with x h h₁ h₂ h₃
    rw [h, h₃, Pi.add_apply, h₁, h₂,
      euclideanFourierDivergence_congr volume frequency EventuallyEq.rfl (hu_add W W'),
      euclideanFourierDivergence_add_right volume frequency (hu U) (hu W) (hu W'), Pi.add_apply, hp_add]
  have smulL (r : ℝ) (U W : H) : B (r • U) W = r • B U W := by
    apply Lp.ext
    filter_upwards [hB (r • U) W, hB U W, Lp.coeFn_smul r (B U W)] with x h h₁ h₂
    rw [h, h₂, Pi.smul_apply, h₁,
      euclideanFourierDivergence_congr volume frequency (hu_smul r U) EventuallyEq.rfl,
      euclideanFourierDivergence_smul_left, Pi.smul_apply, hp_smul]
  have smulR (r : ℝ) (U W : H) : B U (r • W) = r • B U W := by
    apply Lp.ext
    filter_upwards [hB U (r • W), hB U W, Lp.coeFn_smul r (B U W)] with x h h₁ h₂
    rw [h, h₂, Pi.smul_apply, h₁,
      euclideanFourierDivergence_congr volume frequency EventuallyEq.rfl (hu_smul r W),
      euclideanFourierDivergence_smul_right, Pi.smul_apply, hp_smul]
  let L : H →ₗ[ℝ] H →ₗ[ℝ] H := LinearMap.mk₂ ℝ B addL smulL addR smulR
  exact ⟨L.mkContinuous₂ _ hnormB, fun U W => ⟨hB U W, hnormB U W⟩⟩

/-- The positive-time operators form a family continuous in the bilinear
operator norm and retain the spatial smoothing estimate. -/
theorem exists_continuous_heat_bilinearCLM {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1 + ‖x‖) ^ m
    let unweight (U : H) (x : V) := (w x)⁻¹ • U x
    let C := ((2 : ℝ) ^ m * 2) * (2 * (eLpNorm (fun x => (w x)⁻¹) 2 volume).toReal)
    ∃ B : ℝ → H →L[ℝ] H →L[ℝ] H, ContinuousOn B (Set.Ioi 0) ∧ ∀ t > 0, ∀ U W,
      ((B t U W : V → E) =ᵐ[volume] fun x => Real.exp (-(t * ‖x‖ ^ 2)) •
        euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (unweight U) (unweight W) x)) ∧
      ‖B t U W‖ ≤ C * ‖U‖ * ‖W‖ * (Real.sqrt t)⁻¹ := by
  classical
  dsimp only
  let H := Lp E 2 (volume : Measure V)
  let w (x : V) := (1 + ‖x‖) ^ m
  let unweight (U : H) (x : V) := (w x)⁻¹ • U x
  let C := ((2 : ℝ) ^ m * 2) * (2 * (eLpNorm (fun x => (w x)⁻¹) 2 volume).toReal)
  have he (t : ℝ) (ht : 0 < t) := exists_heat_bilinearCLM hfreq hnorm hm ht
  let B (t : ℝ) : H →L[ℝ] H →L[ℝ] H := if ht : 0 < t then (he t ht).choose else 0
  have hb (t : ℝ) (ht : 0 < t) (U W : H) :=
    (he t ht).choose_spec U W
  have hB (t : ℝ) (ht : 0 < t) (U W : H) :
      (B t U W : V → E) =ᵐ[volume] fun x => Real.exp (-(t * ‖x‖ ^ 2)) •
        euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (unweight U) (unweight W) x) := by
    simpa only [B, dif_pos ht] using (hb t ht U W).1
  refine ⟨B, ?_, fun t ht U W => ⟨hB t ht U W, ?_⟩⟩
  · have hcont {a : ℝ} (ha : 0 < a) : ContinuousOn B (Set.Ici a) := by
      let L := ((a / 2)⁻¹ * (Real.sqrt (a / 2))⁻¹) * C
      have hL : 0 ≤ L := by dsimp [L, C]; positivity
      refine (show LipschitzOnWith ⟨L, hL⟩ B (Set.Ici a) from ?_).continuousOn
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs t ht
      change a ≤ s at hs
      change a ≤ t at ht
      rw [dist_eq_norm, dist_eq_norm]
      apply ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg hL (norm_nonneg _))
      intro U W
      let f := unweight U
      let g := unweight W
      let Q (x : V) := euclideanFourierDivergence volume frequency f g x
      let A (x : V) := w x * ∫ y, ‖f y‖ * ‖g (x - y)‖
      have hw (x : V) : 1 ≤ w x := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
      have hw₀ (x : V) : 0 < w x := zero_lt_one.trans_le (hw x)
      have hrep (Y : H) : (fun x => w x • unweight Y x) = (Y : V → E) := by
        funext x
        simp only [unweight, smul_smul, mul_inv_cancel₀ (hw₀ x).ne', one_smul]
      have hweighted (Y : H) : MemLp (fun x => w x • unweight Y x) 2 volume :=
        (hrep Y).symm ▸ Lp.memLp Y
      have hmeas (Y : H) : Measurable (unweight Y) := by
        have hh : Measurable (fun x => (w x)⁻¹) := by dsimp [w]; fun_prop
        exact hh.smul (Lp.stronglyMeasurable Y).measurable
      have h2 (Y : H) : MemLp (unweight Y) 2 volume := by
        apply (Lp.memLp Y).of_le (hmeas Y).aestronglyMeasurable
        filter_upwards with x
        change ‖(w x)⁻¹ • Y x‖ ≤ ‖Y x‖
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hw₀ x).le)]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hw x))
      have hprod (x : V) := integrable_convolutionAmplitude volume (h2 U) (h2 W) x
      have hA (x : V) : 0 ≤ A x := mul_nonneg (hw₀ x).le
        (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hdiv : ∀ᵐ x ∂(volume : Measure V), ‖w x • Q x‖ ≤ ‖x‖ * ‖A x‖ := by
        filter_upwards with x
        have hq : ‖Q x‖ ≤ ‖x‖ * (∫ y, ‖f y‖ * ‖g (x - y)‖) := by
          unfold Q euclideanFourierDivergence
          apply (norm_integral_le_integral_norm _).trans
          rw [← integral_const_mul]
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((hprod x).const_mul _) (Eventually.of_forall fun y => ?_)
          change ‖inner ℂ (frequency x) (f y) • g (x - y)‖ ≤ ‖x‖ * (‖f y‖ * ‖g (x - y)‖)
          rw [norm_smul, ← hnorm x, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
        rw [norm_smul, Real.norm_of_nonneg (hw₀ x).le, Real.norm_of_nonneg (hA x)]
        exact (mul_le_mul_of_nonneg_left hq (hw₀ x).le).trans_eq (by unfold A; ring)
      let I := eLpNorm (fun x => (w x)⁻¹) 2 (volume : Measure V)
      have hi := memLp_polynomialWeight_inv (V := V) hm
      have hn₁ (Y : H) : eLpNorm (unweight Y) 1 volume ≤ I * ‖Y‖ₑ := by
        have hh := (memLp_one_of_weighted_L2 hw₀ hi (hweighted Y)).2
        rwa [hrep Y, ← Lp.enorm_def Y] at hh
      have hn₂ (Y : H) : eLpNorm (fun x => w x * ‖unweight Y x‖) 2 volume = ‖Y‖ₑ := by
        have hh : (fun x => w x * ‖unweight Y x‖) = fun x => ‖Y x‖ := by
          funext x
          rw [← Real.norm_of_nonneg (hw₀ x).le, ← norm_smul]
          exact congrArg norm (congrFun (hrep Y) x)
        rw [hh, eLpNorm_norm, Lp.enorm_def]
      have hAb : eLpNorm A 2 volume ≤ (ENNReal.ofReal ((2 : ℝ) ^ m) * 2) *
          (2 * I * ‖U‖ₑ * ‖W‖ₑ) := by
        have hh := eLpNorm_weighted_convolution_pair_le volume (hmeas U).norm (hmeas W).norm
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) m hprod
        dsimp only at hh
        simp only [eLpNorm_norm] at hh
        rw [hn₂ U, hn₂ W] at hh
        refine hh.trans ?_
        gcongr
        calc
          _ ≤ I * ‖W‖ₑ * ‖U‖ₑ + I * ‖U‖ₑ * ‖W‖ₑ := by
            gcongr
            · exact hn₁ W
            · exact hn₁ U
          _ = _ := by ring
      have hdiff := eLpNorm_heat_projected_divergence_sub_le (frequency := frequency) hdiv ha hs ht
      have hAE : (fun x => (B s U W - B t U W) x) =ᵐ[volume] fun x =>
          Real.exp (-(s * ‖x‖ ^ 2)) • euclideanLeray (frequency x) (w x • Q x) -
          Real.exp (-(t * ‖x‖ ^ 2)) • euclideanLeray (frequency x) (w x • Q x) := by
        filter_upwards [Lp.coeFn_sub (B s U W) (B t U W), hB s (ha.trans_le hs) U W,
          hB t (ha.trans_le ht) U W] with x hx hxs hxt
        rw [hx, Pi.sub_apply, hxs, hxt]
      change ‖B s U W - B t U W‖ ≤ (L * ‖s - t‖) * ‖U‖ * ‖W‖
      have hE := (eLpNorm_congr_ae (p := 2) hAE).le.trans hdiff
      rw [← Lp.enorm_def] at hE
      have hfin : ENNReal.ofReal (((a / 2)⁻¹ * (Real.sqrt (a / 2))⁻¹) * ‖s - t‖) *
          ((ENNReal.ofReal ((2 : ℝ) ^ m) * 2) * (2 * I * ‖U‖ₑ * ‖W‖ₑ)) ≠ ⊤ := by
        have hI : I ≠ ⊤ := hi.2.ne
        finiteness
      have hE' : ‖B s U W - B t U W‖ₑ ≤
          ENNReal.ofReal (((a / 2)⁻¹ * (Real.sqrt (a / 2))⁻¹) * ‖s - t‖) *
            ((ENNReal.ofReal ((2 : ℝ) ^ m) * 2) * (2 * I * ‖U‖ₑ * ‖W‖ₑ)) :=
        hE.trans (by gcongr)
      have hreal := ENNReal.toReal_mono hfin hE'
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
        0 ≤ ((a / 2)⁻¹ * (Real.sqrt (a / 2))⁻¹) * ‖s - t‖),
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 : ℝ) ^ m), ENNReal.toReal_ofNat,
        toReal_enorm] at hreal
      convert hreal using 1 <;> (dsimp [L, C, I]; ring)
    intro t ht
    have ha : 0 < t / 2 := by exact half_pos ht
    have hmem : Set.Ici (t / 2) ∈ 𝓝 t := Ici_mem_nhds (half_lt_self ht)
    exact ((hcont ha).continuousAt hmem).continuousWithinAt
  · have h := (hb t ht U W).2
    rw [show B t = (he t ht).choose from dif_pos ht]
    exact h.trans_eq (by ring)

/-- The Duhamel integral is a bounded bilinear map on continuous paths over
a compact interval, with the same short-time smoothing constant. -/
theorem exists_heatDuhamelCLM {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a T C : ℝ} (ha : 0 < a) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (K : ℝ → E →L[ℝ] E →L[ℝ] E) (hK : ContinuousOn K (Set.Ioi 0))
    (hKnorm : ∀ s > 0, ∀ x y, ‖K s x y‖ ≤ C * ‖x‖ * ‖y‖ * (Real.sqrt (a * s))⁻¹) :
    let P := C(Set.Icc (0 : ℝ) T, E)
    ∃ B : P →L[ℝ] P →L[ℝ] P, ∀ u v,
      (∀ t : Set.Icc (0 : ℝ) T, B u v t =
        ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT u s) (Set.IccExtend hT v s)) ∧
      ‖B u v‖ ≤ (C * (2 * Real.sqrt T / Real.sqrt a)) * ‖u‖ * ‖v‖ := by
  dsimp only
  let P := C(Set.Icc (0 : ℝ) T, E)
  let ext (u : P) := Set.IccExtend hT u
  have hext (u : P) : Continuous (ext u) := continuous_IccExtend_iff.mpr u.continuous
  have hext_norm (u : P) (s : ℝ) (hs : s ∈ Set.Icc 0 T) : ‖ext u s‖ ≤ ‖u‖ := by
    change ‖Set.IccExtend hT u s‖ ≤ ‖u‖
    rw [Set.IccExtend_of_mem hT u hs]
    exact ContinuousMap.norm_coe_le_norm u ⟨s, hs⟩
  let integrand (u v : P) (t s : ℝ) := K (t - s) (ext u s) (ext v s)
  have hdata (u v : P) := continuousOn_bilinear_heatDuhamel ha hC
    (norm_nonneg u) (norm_nonneg v) K hK hKnorm (hext u) (hext v) (hext_norm u) (hext_norm v)
  let D (u v : P) : P :=
    ⟨fun t => ∫ s in 0..(t : ℝ), integrand u v t s,
      continuousOn_iff_continuous_domRestrict.mp (hdata u v).1⟩
  have hbound (u v : P) : ‖D u v‖ ≤ (C * (2 * Real.sqrt T / Real.sqrt a)) * ‖u‖ * ‖v‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    change ‖∫ s in 0..(t : ℝ), integrand u v t s‖ ≤ _
    calc
      _ ≤ (C * ‖u‖ * ‖v‖) * (2 * Real.sqrt (t : ℝ) / Real.sqrt a) := (hdata u v).2 t t.property
      _ ≤ (C * ‖u‖ * ‖v‖) * (2 * Real.sqrt T / Real.sqrt a) := by
        gcongr
        exact t.property.2
      _ = _ := by ring
  have hi (u v : P) (t : Set.Icc (0 : ℝ) T) :
      IntervalIntegrable (integrand u v t) volume 0 t := by
    have hm : AEStronglyMeasurable (integrand u v t) (volume.restrict (Set.Ioc 0 t)) := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      have hKt : ContinuousOn (fun s => K ((t : ℝ) - s)) (Set.Ioo 0 t) :=
        hK.comp (continuous_const.sub continuous_id).continuousOn (fun _ hs => sub_pos.mpr hs.2)
      have hc := (hKt.clm_apply (hext u).continuousOn).clm_apply (hext v).continuousOn
      exact hc.aestronglyMeasurable measurableSet_Ioo
    refine (heatDuhamel_norm_le (M := C * ‖u‖ * ‖v‖) ha t.property.1 (by positivity) hm ?_).1
    intro s hs
    have hs' : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
    exact (hKnorm _ (sub_pos.mpr hs.2) _ _).trans (by
      gcongr
      · exact hext_norm u s hs'
      · exact hext_norm v s hs')
  have addL (u u' v : P) : D (u + u') v = D u v + D u' v := by
    ext t
    change (∫ s in 0..(t : ℝ), integrand (u + u') v t s) =
      (∫ s in 0..(t : ℝ), integrand u v t s) + ∫ s in 0..(t : ℝ), integrand u' v t s
    rw [← intervalIntegral.integral_add (hi u v t) (hi u' v t)]
    apply intervalIntegral.integral_congr
    intro s _
    have he : ext (u + u') s = ext u s + ext u' s := rfl
    simp only [integrand, he, map_add, add_apply]
  have addR (u v v' : P) : D u (v + v') = D u v + D u v' := by
    ext t
    change (∫ s in 0..(t : ℝ), integrand u (v + v') t s) =
      (∫ s in 0..(t : ℝ), integrand u v t s) + ∫ s in 0..(t : ℝ), integrand u v' t s
    rw [← intervalIntegral.integral_add (hi u v t) (hi u v' t)]
    apply intervalIntegral.integral_congr
    intro s _
    have he : ext (v + v') s = ext v s + ext v' s := rfl
    simp only [integrand, he, map_add]
  have smulL (r : ℝ) (u v : P) : D (r • u) v = r • D u v := by
    ext t
    change (∫ s in 0..(t : ℝ), integrand (r • u) v t s) =
      r • ∫ s in 0..(t : ℝ), integrand u v t s
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro s _
    have he : ext (r • u) s = r • ext u s := rfl
    simp only [integrand, he, map_smul, smul_apply]
  have smulR (r : ℝ) (u v : P) : D u (r • v) = r • D u v := by
    ext t
    change (∫ s in 0..(t : ℝ), integrand u (r • v) t s) =
      r • ∫ s in 0..(t : ℝ), integrand u v t s
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro s _
    have he : ext (r • v) s = r • ext v s := rfl
    simp only [integrand, he, map_smul]
  let L : P →ₗ[ℝ] P →ₗ[ℝ] P := LinearMap.mk₂ ℝ D addL smulL addR smulR
  exact ⟨L.mkContinuous₂ _ hbound, fun u v => ⟨fun _ => rfl, hbound u v⟩⟩


/-- Heat evolution of the weighted Fourier representative. -/
noncomputable def heatL2 {V E : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure V}
    (t : ℝ) (U : Lp E 2 μ) : Lp E 2 μ :=
  (memLp_heat_multiplier (Lp.memLp U) (le_max_right t 0)).1.toLp
    (fun x => Real.exp (-(max t 0 * ‖x‖ ^ 2)) • U x)

theorem heatL2_ae_eq {V E : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure V}
    (t : ℝ) (U : Lp E 2 μ) :
    (heatL2 t U : V → E) =ᵐ[μ] fun x => Real.exp (-(max t 0 * ‖x‖ ^ 2)) • U x :=
  (memLp_heat_multiplier (Lp.memLp U) (le_max_right t 0)).1.coeFn_toLp

theorem heatL2_zero {V E : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure V} (U : Lp E 2 μ) :
    heatL2 0 U = U := by
  apply Lp.ext
  simpa using heatL2_ae_eq 0 U

/-- The nonnegative-time heat semigroup law holds on weighted L² classes. -/
theorem heatL2_add_time {V E : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure V}
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (U : Lp E 2 μ) :
    heatL2 (s + t) U = heatL2 s (heatL2 t U) := by
  apply Lp.ext
  filter_upwards [heatL2_ae_eq (s + t) U, heatL2_ae_eq s (heatL2 t U), heatL2_ae_eq t U]
    with x hst h₁ h₂
  rw [hst, h₁, h₂, smul_smul, ← Real.exp_add, max_eq_left hs, max_eq_left ht,
    max_eq_left (add_nonneg hs ht)]
  congr 2
  ring


/-- The free heat step is a continuous linear contraction on Fourier L². -/
noncomputable def heatL2CLM {V E : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure V} (t : ℝ) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ := by
  let L : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ :=
    { toFun := heatL2 t
      map_add' := by
        intro U W
        apply Lp.ext
        filter_upwards [heatL2_ae_eq t (U + W), heatL2_ae_eq t U, heatL2_ae_eq t W,
          Lp.coeFn_add U W, Lp.coeFn_add (heatL2 t U) (heatL2 t W)] with x h hU hW hu ho
        rw [h, hu, ho, Pi.add_apply, Pi.add_apply, hU, hW, smul_add]
      map_smul' := by
        intro r U
        apply Lp.ext
        filter_upwards [heatL2_ae_eq t (r • U), heatL2_ae_eq t U, Lp.coeFn_smul r U,
          Lp.coeFn_smul r (heatL2 t U)] with x h hU hu ho
        rw [RingHom.id_apply, h, hu, ho, Pi.smul_apply, Pi.smul_apply, hU, smul_comm] }
  refine L.mkContinuous 1 (fun U => ?_)
  change ‖heatL2 t U‖ ≤ 1 * ‖U‖
  rw [one_mul]
  have h := (memLp_heat_multiplier (Lp.memLp U) (le_max_right t 0)).2
  have hn : ‖heatL2 t U‖ₑ ≤ ‖U‖ₑ := by
    unfold heatL2
    rw [Lp.enorm_toLp, Lp.enorm_def U]
    exact h
  simpa only [toReal_enorm] using ENNReal.toReal_mono (by finiteness : ‖U‖ₑ ≠ ⊤) hn

@[simp] theorem heatL2CLM_apply {V E : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure V}
    (t : ℝ) (U : Lp E 2 μ) : heatL2CLM t U = heatL2 t U := rfl


/-- Any positive-time Fourier family obtained by heating a fixed symbol
obeys the same restart composition law as the heat semigroup. -/
theorem heatL2_comp_of_fourierSymbol {V E : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure V}
    {a : ℝ} (ha : 0 ≤ a) (K : ℝ → Lp E 2 μ) (Q : V → E)
    (hK : ∀ t > 0, (K t : V → E) =ᵐ[μ] fun x => Real.exp (-(a * t * ‖x‖ ^ 2)) • Q x)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    heatL2 (a * s) (K t) = K (s + t) := by
  apply Lp.ext
  filter_upwards [heatL2_ae_eq (a * s) (K t), hK t ht, hK (s + t) (add_pos_of_nonneg_of_pos hs ht)]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, smul_smul, ← Real.exp_add, max_eq_left (mul_nonneg ha hs)]
  congr 2
  ring

/-- If the heat and nonlinear propagators have the restart composition
law, splitting the original Duhamel integral gives the restarted equation. -/
theorem mild_restart_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    (S : ℝ → E →L[ℝ] E) (K : ℝ → E →L[ℝ] E →L[ℝ] E)
    (u : ℝ → E) (initial : E)
    (hS : S (t - r) (S r initial) = S t initial)
    (hK : ∀ s ∈ Set.Ioo 0 r, S (t - r) (K (r - s) (u s) (u s)) = K (t - s) (u s) (u s))
    (hri : IntervalIntegrable (fun s => K (r - s) (u s) (u s)) volume 0 r)
    (hti : IntervalIntegrable (fun s => K (t - s) (u s) (u s)) volume 0 t)
    (hur : u r = S r initial + ∫ s in 0..r, K (r - s) (u s) (u s))
    (hut : u t = S t initial + ∫ s in 0..t, K (t - s) (u s) (u s)) :
    u t = S (t - r) (u r) + ∫ s in r..t, K (t - s) (u s) (u s) := by
  have he : (∫ s in 0..r, S (t - r) (K (r - s) (u s) (u s))) =
      ∫ s in 0..r, K (t - s) (u s) (u s) := by
    simp only [intervalIntegral.integral_of_le hr]
    rw [← restrict_Ioo_eq_restrict_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hK s hs
  have hr' : r ∈ Set.uIcc (0 : ℝ) t := by
    rw [Set.uIcc_of_le (hr.trans hrt)]
    exact ⟨hr, hrt⟩
  have hti₁ := hti.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hr')
  have hti₂ := hti.mono_set (Set.uIcc_subset_uIcc hr' Set.right_mem_uIcc)
  rw [hut, hur, map_add, hS, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hri, he,
    add_assoc, intervalIntegral.integral_add_adjacent_intervals hti₁ hti₂]


/-- Compatible mild pieces compose across a join. This is the converse
calculation to the restart identity, with the adjacently integrated
nonlinear terms recovered after applying the heat step. -/
theorem mild_join_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b r t : ℝ} (hbr : b ≤ r)
    (S : ℝ → E →L[ℝ] E) (K : ℝ → E →L[ℝ] E →L[ℝ] E) (u : ℝ → E)
    (hS : S (t - r) (S (r - b) (u b)) = S (t - b) (u b))
    (hK : ∀ s ∈ Set.Ioo b r, S (t - r) (K (r - s) (u s) (u s)) = K (t - s) (u s) (u s))
    (hri : IntervalIntegrable (fun s => K (r - s) (u s) (u s)) volume b r)
    (hti₁ : IntervalIntegrable (fun s => K (t - s) (u s) (u s)) volume b r)
    (hti₂ : IntervalIntegrable (fun s => K (t - s) (u s) (u s)) volume r t)
    (hur : u r = S (r - b) (u b) + ∫ s in b..r, K (r - s) (u s) (u s))
    (hut : u t = S (t - r) (u r) + ∫ s in r..t, K (t - s) (u s) (u s)) :
    u t = S (t - b) (u b) + ∫ s in b..t, K (t - s) (u s) (u s) := by
  have he : (∫ s in b..r, S (t - r) (K (r - s) (u s) (u s))) =
      ∫ s in b..r, K (t - s) (u s) (u s) := by
    simp only [intervalIntegral.integral_of_le hbr]
    rw [← restrict_Ioo_eq_restrict_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hK s hs
  rw [hut, hur, map_add, hS, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hri, he,
    add_assoc, intervalIntegral.integral_add_adjacent_intervals hti₁ hti₂]

/-- The diagonal singularity of the heat-divergence kernel is integrable
on every subinterval ending at or before the observation time. -/
theorem intervalIntegrable_heatDuhamel_path {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (K : ℝ → E →L[ℝ] E →L[ℝ] E) (hc : ContinuousOn K (Set.Ioi 0))
    (hKn : ∀ s > 0, ∀ y z, ‖K s y z‖ ≤ C * ‖y‖ * ‖z‖ * (Real.sqrt (a*s))⁻¹)
    (v : ℝ → E) (hv : Continuous v) (b r t : ℝ) (hb : 0 ≤ b) (hbr : b ≤ r) (hrt : r ≤ t) :
    IntervalIntegrable (fun s => K (t-s) (v s) (v s)) volume b r := by
  let V : C(Set.Icc (0 : ℝ) t, E) := ⟨fun s => v s, hv.comp continuous_subtype_val⟩
  have hm : AEStronglyMeasurable (fun s => K (t-s) (v s) (v s))
      (volume.restrict (Set.Ioc 0 t)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have hKt : ContinuousOn (fun s => K (t-s)) (Set.Ioo 0 t) :=
      hc.comp (continuous_const.sub continuous_id).continuousOn (fun _ hs => sub_pos.mpr hs.2)
    exact ((hKt.clm_apply hv.continuousOn).clm_apply hv.continuousOn).aestronglyMeasurable measurableSet_Ioo
  have hi := (heatDuhamel_norm_le (M := C * ‖V‖ * ‖V‖) ha (hb.trans (hbr.trans hrt))
    (by positivity) hm (by
      intro s hs
      have hvs : ‖v s‖ ≤ ‖V‖ := ContinuousMap.norm_coe_le_norm V ⟨s, hs.1.le, hs.2.le⟩
      exact (hKn _ (sub_pos.mpr hs.2) _ _).trans (by gcongr))).1
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hbr).mpr
    (hi.1.mono_set (Set.Ioc_subset_Ioc hb hrt))

/-- Paste a local mild path to a solution started at its endpoint. The
joined path retains the equation based at time zero throughout both intervals. -/
theorem exists_joined_mild_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (S : ℝ → E →L[ℝ] E) (K : ℝ → E →L[ℝ] E →L[ℝ] E)
    (hS : ∀ d ≥ 0, ∀ b ≥ 0, ∀ y, S d (S b y) = S (d + b) y)
    (hK : ∀ d ≥ 0, ∀ b > 0, ∀ y, S d (K b y y) = K (d + b) y y)
    (hi : ∀ v : ℝ → E, Continuous v → ∀ b r t : ℝ, 0 ≤ b → b ≤ r → r ≤ t →
      IntervalIntegrable (fun s => K (t - s) (v s) (v s)) volume b r)
    (u v : ℝ → E) (hu : Continuous u) (hv : Continuous v) (hmatch : v 0 = u T)
    (huEq : ∀ t ∈ Set.Icc 0 T, u t = S t (u 0) + ∫ s in 0..t, K (t-s) (u s) (u s))
    (hvEq : ∀ t ∈ Set.Icc 0 δ, v t = S t (u T) + ∫ s in 0..t, K (t-s) (v s) (v s)) :
    ∃ z : ℝ → E, Continuous z ∧ (∀ t ≤ T, z t = u t) ∧ (∀ t ≥ T, z t = v (t-T)) ∧
      ∀ t ∈ Set.Icc 0 (T+δ), z t = S t (z 0) + ∫ s in 0..t, K (t-s) (z s) (z s) := by
  let z (s : ℝ) := if s ≤ T then u s else v (s - T)
  have hc : Continuous z := hu.if_le (hv.comp (continuous_id.sub continuous_const))
    continuous_id continuous_const (fun x hx => by change x = T at hx; subst x; simpa using hmatch.symm)
  have hl (s : ℝ) (hs : s ≤ T) : z s = u s := if_pos hs
  have hr (s : ℝ) (hs : T ≤ s) : z s = v (s - T) := by
    rcases hs.eq_or_lt with h | h
    · subst s; simpa [hl T le_rfl] using hmatch.symm
    · exact if_neg h.not_ge
  have hleft (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      z t = S t (z 0) + ∫ s in 0..t, K (t-s) (z s) (z s) := by
    rw [hl t ht.2, hl 0 hT, huEq t ht]
    congr 1
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht.1]
    intro s hs
    simp only [hl s (hs.2.trans ht.2)]
  refine ⟨z, hc, hl, hr, ?_⟩
  intro t ht
  by_cases h : t ≤ T
  · exact hleft t ⟨ht.1, h⟩
  have hTt := (lt_of_not_ge h).le
  have hdt : t - T ∈ Set.Icc 0 δ := ⟨sub_nonneg.mpr hTt, by linarith [ht.2]⟩
  have hright : z t = S (t - T) (z T) + ∫ s in T..t, K (t-s) (z s) (z s) := by
    rw [hr t hTt, hl T le_rfl, hvEq (t-T) hdt]
    congr 1
    let F (s : ℝ) := K (t - T - s) (v s) (v s)
    change (∫ s in 0..t-T, F s) = _
    rw [← sub_self T, ← intervalIntegral.integral_comp_sub_right F T]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hTt]
    intro s hs
    unfold F
    simp only [hr s hs.1, show t - T - (s-T) = t-s by ring]
  have hsem := hS (t-T) hdt.1 T hT (z 0)
  have hcomp (s : ℝ) (hs : s ∈ Set.Ioo 0 T) := hK (t-T) hdt.1 (T-s) (sub_pos.mpr hs.2) (z s)
  have hj := mild_join_identity hT S K z (t := t)
    (by simpa using hsem) (fun s hs => by simpa only [sub_add_sub_cancel] using hcomp s hs)
    (hi z hc 0 T T le_rfl hT le_rfl) (hi z hc 0 T t le_rfl hT hTt)
    (hi z hc T t t hT hTt le_rfl) (by simpa using hleft T ⟨hT, le_rfl⟩) hright
  simpa using hj

/-- Iterate compatible extensions of fixed positive length. Every bounded
time interval of the resulting continuous path agrees with a verified prefix. -/
theorem exists_global_path_of_uniform_extension {E : Type*} [TopologicalSpace E]
    {δ : ℝ} (hδ : 0 < δ) (P : ℝ → (ℝ → E) → Prop)
    (hstart : ∃ u, Continuous u ∧ P δ u)
    (hext : ∀ T ≥ δ, ∀ u, Continuous u → P T u →
      ∃ v, Continuous v ∧ P (T + δ) v ∧ ∀ t ≤ T, v t = u t) :
    ∃ z : ℝ → E, Continuous z ∧ ∀ t : ℝ, ∃ T > t, ∃ u, P T u ∧ ∀ s ≤ T, z s = u s := by
  classical
  let L (n : ℕ) := (n : ℝ) * δ + δ
  have hL (n : ℕ) : δ ≤ L n := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hδ.le)
  have hsucc (n : ℕ) : L (n+1) = L n + δ := by dsimp [L]; push_cast; ring
  have hmono : Monotone L := fun i j hij =>
    add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hδ.le) _
  let Prefix (n : ℕ) := {u : ℝ → E // Continuous u ∧ P (L n) u}
  obtain ⟨u₀, hc₀, hp₀⟩ := hstart
  let first : Prefix 0 := ⟨u₀, hc₀, by simpa [L] using hp₀⟩
  have step (n : ℕ) (u : Prefix n) :
      ∃ v : Prefix (n+1), ∀ s ≤ L n, v.val s = u.val s := by
    obtain ⟨v, hc, hp, hagree⟩ := hext (L n) (hL n) u.val u.property.1 u.property.2
    exact ⟨⟨v, hc, hsucc n ▸ hp⟩, hagree⟩
  let paths (n : ℕ) : Prefix n := Nat.rec first (fun i u => (step i u).choose) n
  have agree (n m : ℕ) (hnm : n ≤ m) (s : ℝ) (hs : s ≤ L n) :
      (paths m).val s = (paths n).val s := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      exact ((step m (paths m)).choose_spec s (hs.trans (hmono hnm))).trans ih
  have cover (t : ℝ) : ∃ n : ℕ, t < L n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
    exact ⟨n, ((div_lt_iff₀ hδ).mp hn).trans_le (le_add_of_nonneg_right hδ.le)⟩
  let z (t : ℝ) := (paths (cover t).choose).val t
  have restrictPath (n : ℕ) (s : ℝ) (hs : s ≤ L n) : z s = (paths n).val s := by
    let j := (cover s).choose
    have hj : s ≤ L j := (cover s).choose_spec.le
    rcases le_total j n with h | h
    · exact (agree j n h s hj).symm
    · exact agree n j h s hs
  refine ⟨z, continuous_iff_continuousAt.mpr (fun t => ?_), fun t => ?_⟩
  · obtain ⟨n, hn⟩ := cover t
    have heq : z =ᶠ[𝓝 t] (paths n).val :=
      (gt_mem_nhds hn).mono fun s hs => restrictPath n s hs.le
    exact (paths n).property.1.continuousAt.congr_of_eventuallyEq heq
  · obtain ⟨n, hn⟩ := cover t
    exact ⟨L n, hn, (paths n).val, (paths n).property.2, restrictPath n⟩

/-- Local Euclidean mild evolution in the weighted Fourier Sobolev space.
The chosen time interval depends only on the norm bound and viscosity. -/
theorem exists_uniform_euclidean_mild_solution {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {ν : ℝ} (hν : 0 < ν) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1 + ‖x‖) ^ m
    let unweight (U : H) (x : V) := (w x)⁻¹ • U x
    let a := ν * (2 * Real.pi) ^ 2
    let σ : ℂ := -(2 * Real.pi) * Complex.I
    ∃ (K : ℝ → H →L[ℝ] H →L[ℝ] H) (C : ℝ), 0 ≤ C ∧ ContinuousOn K (Set.Ioi 0) ∧
      (∀ s > 0, ∀ Y Z : H, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹) ∧
      (∀ t > 0, ∀ Y Z : H, (K t Y Z : V → E) =ᵐ[volume] fun x =>
        σ • (Real.exp (-(a * t * ‖x‖ ^ 2)) • euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (unweight Y) (unweight Z) x))) ∧
      ∀ M : ℝ, 0 ≤ M → ∃ (T : ℝ) (hT : 0 < T), ∀ initial : H, ‖initial‖ ≤ M →
      ∃ (free : ℝ → H) (U : C(Set.Icc (0 : ℝ) T, H)), Continuous free ∧
      (∀ t ≥ 0, (free t : V → E) =ᵐ[volume] fun x =>
        Real.exp (-(a * t * ‖x‖ ^ 2)) • initial x) ∧
      U ⟨0, le_rfl, hT.le⟩ = initial ∧ ‖U‖ ≤ 2 * M ∧
      (∀ t : Set.Icc (0 : ℝ) T, U t = free t +
        ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT.le U s) (Set.IccExtend hT.le U s)) ∧
      (∀ W : C(Set.Icc (0 : ℝ) T, H), ‖W‖ ≤ 2 * M →
        (∀ t : Set.Icc (0 : ℝ) T, W t = free t +
          ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT.le W s) (Set.IccExtend hT.le W s)) →
        W = U) ∧
      ∀ r t : Set.Icc (0 : ℝ) T, (r : ℝ) ≤ t →
        U t = heatL2 (a * ((t : ℝ) - r)) (U r) +
          ∫ s in (r : ℝ)..(t : ℝ), K ((t : ℝ) - s)
            (Set.IccExtend hT.le U s) (Set.IccExtend hT.le U s) := by
  dsimp only
  let H := Lp E 2 (volume : Measure V)
  let a := ν * (2 * Real.pi) ^ 2
  let σ : ℂ := -(2 * Real.pi) * Complex.I
  have ha : 0 < a := mul_pos hν (sq_pos_of_pos (by positivity))
  obtain ⟨B, hBc, hB⟩ := exists_continuous_heat_bilinearCLM hfreq hnorm hm
  let K (t : ℝ) : H →L[ℝ] H →L[ℝ] H := σ • B (a * t)
  have hc : ContinuousOn K (Set.Ioi 0) := by
    unfold K
    have hb : ContinuousOn (fun t => B (a * t)) (Set.Ioi 0) :=
      hBc.comp (continuous_const.mul continuous_id).continuousOn (fun _ ht => mul_pos ha ht)
    exact hb.const_smul σ
  let C := ‖σ‖ * (((2 : ℝ) ^ m * 2) *
    (2 * (eLpNorm (fun x : V => ((1 + ‖x‖) ^ m)⁻¹) 2 volume).toReal))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hKn (s : ℝ) (hs : 0 < s) (Y Z : H) :
      ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹ := by
    change ‖σ • B (a * s) Y Z‖ ≤ _
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hB (a * s) (mul_pos ha hs) Y Z).2 (norm_nonneg _)).trans_eq
      (by dsimp [C]; ring)
  have hKrep (t : ℝ) (ht : 0 < t) (Y Z : H) :
      (K t Y Z : V → E) =ᵐ[volume] fun x => σ •
        (Real.exp (-(a * t * ‖x‖ ^ 2)) • euclideanLeray (frequency x)
          (((1 + ‖x‖) ^ m : ℝ) • euclideanFourierDivergence volume frequency
            (fun y => (((1 + ‖y‖) ^ m : ℝ))⁻¹ • Y y)
            (fun y => (((1 + ‖y‖) ^ m : ℝ))⁻¹ • Z y) x)) := by
    filter_upwards [Lp.coeFn_smul σ (B (a * t) Y Z), (hB (a * t) (mul_pos ha ht) Y Z).1]
      with x hx hBx
    change (σ • B (a * t) Y Z) x = _
    rw [hx, Pi.smul_apply, hBx]
  refine ⟨K, C, hC, hc, hKn, hKrep, ?_⟩
  intro M hM₀
  let T := (Real.sqrt a / (16 * (C + 1) * (M + 1))) ^ 2
  have hden : 0 < 16 * (C + 1) * (M + 1) := by positivity
  have hq : 0 < Real.sqrt a / (16 * (C + 1) * (M + 1)) :=
    div_pos (Real.sqrt_pos.mpr ha) hden
  have hT : 0 < T := sq_pos_of_pos hq
  let c := C * (2 * Real.sqrt T / Real.sqrt a)
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hsmall : 4 * c * M ≤ 1 / 2 := by
    dsimp [c, T]
    rw [Real.sqrt_sq hq.le]
    have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hC₁ : C + 1 ≠ 0 := by positivity
    have hM₁ : M + 1 ≠ 0 := by positivity
    have he : 4 * (C * (2 * (Real.sqrt a / (16 * (C + 1) * (M + 1))) / Real.sqrt a)) * M =
        (C * M) / (2 * (C + 1) * (M + 1)) := by field_simp; ring
    rw [he, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨D, hD⟩ := exists_heatDuhamelCLM ha hT.le hC K hc hKn
  refine ⟨T, hT, ?_⟩
  intro initial hM
  obtain ⟨heat, hheat, hheat₀, hheatrep⟩ := exists_continuous_heat_L2 (Lp.memLp initial)
  let free (t : ℝ) := heat (a * t)
  have hfreec : Continuous free := hheat.comp (continuous_const.mul continuous_id)
  have hfree₀ : free 0 = initial := by
    simpa [free] using hheat₀
  let freePath : C(Set.Icc (0 : ℝ) T, H) :=
    ⟨fun t => free t, hfreec.comp continuous_subtype_val⟩
  have hfreeM : ‖freePath‖ ≤ M := by
    apply (ContinuousMap.norm_le _ hM₀).2
    intro t
    have h := (hheatrep (a * (t : ℝ))).1
    rw [← Lp.enorm_def] at h
    change ‖heat (a * (t : ℝ))‖ ≤ M
    have hn := ENNReal.toReal_mono (by finiteness : ‖initial‖ₑ ≠ ⊤) h
    simp only [toReal_enorm] at hn
    exact hn.trans hM
  obtain ⟨U, hU, huniq⟩ := existsUnique_mild_fixedPoint D freePath hM₀ hc₀ hfreeM
    (fun u v => (hD u v).2) hsmall
  have hUeq (t : Set.Icc (0 : ℝ) T) : U t = free t +
      ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT.le U s) (Set.IccExtend hT.le U s) := by
    have he := congrArg (fun u : C(Set.Icc (0 : ℝ) T, H) => u t) hU.2
    change U t = free t + D U U t at he
    rwa [(hD U U).1 t] at he
  have hfreerep (t : ℝ) (ht : 0 ≤ t) :
      (free t : V → E) =ᵐ[volume] fun x => Real.exp (-(a * t * ‖x‖ ^ 2)) • initial x := by
    simpa [free, max_eq_left (mul_nonneg ha.le ht)] using (hheatrep (a * t)).2
  have hfreeS (t : ℝ) (ht : 0 ≤ t) : free t = heatL2 (a * t) initial := by
    apply Lp.ext
    refine (hfreerep t ht).trans ?_
    simpa only [max_eq_left (mul_nonneg ha.le ht)] using (heatL2_ae_eq (a * t) initial).symm
  refine ⟨free, U, hfreec, hfreerep, ?_, hU.1, hUeq, ?_, ?_⟩
  · simpa only [intervalIntegral.integral_same, add_zero, hfree₀] using hUeq ⟨0, le_rfl, hT.le⟩
  · intro W hW hWeq
    apply huniq W
    refine ⟨hW, ?_⟩
    apply ContinuousMap.ext
    intro t
    change W t = free t + D W W t
    rw [(hD W W).1 t]
    exact hWeq t
  · intro r t hrt
    let u := Set.IccExtend hT.le U
    let S (d : ℝ) : H →L[ℝ] H := heatL2CLM (a * d)
    have hu : Continuous u := continuous_IccExtend_iff.mpr U.continuous
    have hu_eq (q : Set.Icc (0 : ℝ) T) : u q = U q :=
      Set.IccExtend_of_mem hT.le U q.property
    have hi (q : Set.Icc (0 : ℝ) T) :
        IntervalIntegrable (fun s => K ((q : ℝ) - s) (u s) (u s)) volume 0 q :=
      intervalIntegrable_heatDuhamel_path ha hC K hc hKn u hu 0 q q le_rfl q.property.1 le_rfl
    have hS : S ((t : ℝ) - r) (S r initial) = S t initial := by
      change heatL2 (a * ((t : ℝ) - r)) (heatL2 (a * (r : ℝ)) initial) =
        heatL2 (a * (t : ℝ)) initial
      rw [← heatL2_add_time (mul_nonneg ha.le (sub_nonneg.mpr hrt))
        (mul_nonneg ha.le r.property.1)]
      congr 1
      ring
    have hcomp (s : ℝ) (hs : s ∈ Set.Ioo 0 (r : ℝ)) :
        S ((t : ℝ) - r) (K ((r : ℝ) - s) (u s) (u s)) =
          K ((t : ℝ) - s) (u s) (u s) := by
      let F (d : ℝ) := K d (u s) (u s)
      let Q (x : V) := σ • euclideanLeray (frequency x)
        (((1 + ‖x‖) ^ m : ℝ) • euclideanFourierDivergence volume frequency
          (fun y => (((1 + ‖y‖) ^ m : ℝ))⁻¹ • u s y)
          (fun y => (((1 + ‖y‖) ^ m : ℝ))⁻¹ • u s y) x)
      have hF (d : ℝ) (hd : 0 < d) :
          (F d : V → E) =ᵐ[volume] fun x => Real.exp (-(a * d * ‖x‖ ^ 2)) • Q x := by
        filter_upwards [hKrep d hd (u s) (u s)] with x hx
        exact hx.trans (smul_comm σ (Real.exp (-(a * d * ‖x‖ ^ 2))) _)
      have h := heatL2_comp_of_fourierSymbol ha.le F Q hF
        (sub_nonneg.mpr hrt) (sub_pos.mpr hs.2)
      change S ((t : ℝ) - r) (F ((r : ℝ) - s)) = F ((t : ℝ) - s)
      rw [show (t : ℝ) - s = ((t : ℝ) - r) + ((r : ℝ) - s) by ring]
      exact h
    have hEq (q : Set.Icc (0 : ℝ) T) :
        u q = S q initial + ∫ s in 0..(q : ℝ), K ((q : ℝ) - s) (u s) (u s) := by
      rw [hu_eq q, hUeq q, hfreeS q q.property.1]
      rfl
    have h := mild_restart_identity r.property.1 hrt S K u initial hS hcomp
      (hi r) (hi t) (hEq r) (hEq t)
    rw [hu_eq r, hu_eq t] at h
    exact h

theorem exists_euclidean_mild_solution {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {ν : ℝ} (hν : 0 < ν)
    (initial : Lp E 2 (volume : Measure V)) {M : ℝ} (hM : ‖initial‖ ≤ M) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1 + ‖x‖) ^ m
    let unweight (U : H) (x : V) := (w x)⁻¹ • U x
    let a := ν * (2 * Real.pi) ^ 2
    let σ : ℂ := -(2 * Real.pi) * Complex.I
    ∃ (T : ℝ) (hT : 0 < T) (K : ℝ → H →L[ℝ] H →L[ℝ] H)
      (free : ℝ → H) (U : C(Set.Icc (0 : ℝ) T, H)),
      ContinuousOn K (Set.Ioi 0) ∧ Continuous free ∧
      (∀ t > 0, ∀ Y Z : H, (K t Y Z : V → E) =ᵐ[volume] fun x =>
        σ • (Real.exp (-(a * t * ‖x‖ ^ 2)) • euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (unweight Y) (unweight Z) x))) ∧
      (∀ t ≥ 0, (free t : V → E) =ᵐ[volume] fun x =>
        Real.exp (-(a * t * ‖x‖ ^ 2)) • initial x) ∧
      U ⟨0, le_rfl, hT.le⟩ = initial ∧ ‖U‖ ≤ 2 * M ∧
      (∀ t : Set.Icc (0 : ℝ) T, U t = free t +
        ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT.le U s) (Set.IccExtend hT.le U s)) ∧
      (∀ W : C(Set.Icc (0 : ℝ) T, H), ‖W‖ ≤ 2 * M →
        (∀ t : Set.Icc (0 : ℝ) T, W t = free t +
          ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT.le W s) (Set.IccExtend hT.le W s)) →
        W = U) ∧
      ∀ r t : Set.Icc (0 : ℝ) T, (r : ℝ) ≤ t →
        U t = heatL2 (a * ((t : ℝ) - r)) (U r) +
          ∫ s in (r : ℝ)..(t : ℝ), K ((t : ℝ) - s)
            (Set.IccExtend hT.le U s) (Set.IccExtend hT.le U s) := by
  obtain ⟨K, C, _, hc, _, hKrep, hlocal⟩ := exists_uniform_euclidean_mild_solution hfreq hnorm hm hν
  obtain ⟨T, hT, hsolve⟩ := hlocal M ((norm_nonneg initial).trans hM)
  obtain ⟨free, U, hfc, hrest⟩ := hsolve initial hM
  exact ⟨T, hT, K, free, U, hc, hfc, hKrep, hrest⟩

/-- Two continuous mild paths with the same free evolution agree on a
short interval determined by their common norm bound. -/
theorem eq_mild_paths_of_short_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a T C M : ℝ} (ha : 0 < a) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hsmall : 2 * (C * (2 * Real.sqrt T / Real.sqrt a)) * M < 1)
    (K : ℝ → E →L[ℝ] E →L[ℝ] E) (hK : ContinuousOn K (Set.Ioi 0))
    (hKnorm : ∀ s > 0, ∀ x y, ‖K s x y‖ ≤ C * ‖x‖ * ‖y‖ * (Real.sqrt (a * s))⁻¹)
    (free : ℝ → E) {u v : C(Set.Icc (0 : ℝ) T, E)} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M)
    (huEq : ∀ t : Set.Icc (0 : ℝ) T, u t = free t +
      ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT u s) (Set.IccExtend hT u s))
    (hvEq : ∀ t : Set.Icc (0 : ℝ) T, v t = free t +
      ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT v s) (Set.IccExtend hT v s)) :
    u = v := by
  obtain ⟨B, hB⟩ := exists_heatDuhamelCLM ha hT hC K hK hKnorm
  have he : u - v = B u u - B v v := by
    apply ContinuousMap.ext
    intro t
    change u t - v t = B u u t - B v v t
    rw [huEq t, hvEq t, (hB u u).1 t, (hB v v).1 t, add_sub_add_left_eq_sub]
  have hsplit : B u u - B v v = B (u - v) u + B v (u - v) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  let c := C * (2 * Real.sqrt T / Real.sqrt a)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hdiff : ‖u - v‖ ≤ (2 * c * M) * ‖u - v‖ := by
    calc
      _ = ‖B (u - v) u + B v (u - v)‖ := congrArg norm (he.trans hsplit)
      _ ≤ ‖B (u - v) u‖ + ‖B v (u - v)‖ := norm_add_le _ _
      _ ≤ c * ‖u - v‖ * M + c * M * ‖u - v‖ := by
        apply add_le_add
        · exact ((hB (u - v) u).2).trans (by gcongr)
        · exact ((hB v (u - v)).2).trans (by gcongr)
      _ = _ := by ring
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  by_contra hne
  have hp := lt_of_le_of_ne (norm_nonneg (u - v)) (Ne.symm hne)
  exact (not_lt_of_ge hdiff) (by nlinarith [mul_lt_mul_of_pos_right hsmall hp])

/-- Restart-compatible mild paths with the same initial value agree
throughout their common interval. A uniformly short step propagates
agreement from the last point of coincidence. -/
theorem eqOn_restart_mild_paths {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a T C M δ : ℝ} (ha : 0 < a)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hsmall : 2 * (C * (2 * Real.sqrt δ / Real.sqrt a)) * M < 1)
    (S : ℝ → E →L[ℝ] E) (K : ℝ → E →L[ℝ] E →L[ℝ] E)
    (hK : ContinuousOn K (Set.Ioi 0))
    (hKnorm : ∀ s > 0, ∀ x y, ‖K s x y‖ ≤ C * ‖x‖ * ‖y‖ * (Real.sqrt (a * s))⁻¹)
    {u v : ℝ → E} (hu : Continuous u) (hv : Continuous v) (hinit : u 0 = v 0)
    (huM : ∀ s ∈ Set.Icc 0 T, ‖u s‖ ≤ M) (hvM : ∀ s ∈ Set.Icc 0 T, ‖v s‖ ≤ M)
    (huE : ∀ r ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc r T,
      u t = S (t - r) (u r) + ∫ s in r..t, K (t - s) (u s) (u s))
    (hvE : ∀ r ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc r T,
      v t = S (t - r) (v r) + ∫ s in r..t, K (t - s) (v s) (v s)) :
    Set.EqOn u v (Set.Icc 0 T) := by
  intro t ht
  let agree := Set.Icc (0 : ℝ) t ∩ {s | u s = v s}
  have hcompact : IsCompact agree := isCompact_Icc.inter_right (isClosed_eq hu hv)
  obtain ⟨r, hr, hgreat⟩ := hcompact.exists_isGreatest ⟨0, ⟨⟨le_rfl, ht.1⟩, hinit⟩⟩
  have hrT : r ∈ Set.Icc 0 T := ⟨hr.1.1, hr.1.2.trans ht.2⟩
  rcases eq_or_lt_of_le hr.1.2 with he | hrt
  · exact he ▸ hr.2
  exfalso
  let d := min δ (t - r)
  have hd : 0 < d := lt_min hδ (sub_pos.mpr hrt)
  have hreach : r + d ≤ t := by linarith [min_le_right δ (t - r)]
  have hshift (s : Set.Icc (0 : ℝ) d) : r + (s : ℝ) ∈ Set.Icc 0 T :=
    ⟨add_nonneg hrT.1 s.property.1, by linarith [s.property.2, hreach, ht.2]⟩
  let shift (z : ℝ → E) (hz : Continuous z) : C(Set.Icc (0 : ℝ) d, E) :=
    ⟨fun s => z (r + (s : ℝ)), hz.comp (continuous_const.add continuous_subtype_val)⟩
  have hnorm (z : ℝ → E) (hz : Continuous z) (hb : ∀ s ∈ Set.Icc 0 T, ‖z s‖ ≤ M) :
      ‖shift z hz‖ ≤ M := (ContinuousMap.norm_le _ hM).2 fun s => hb _ (hshift s)
  have hstep : 2 * (C * (2 * Real.sqrt d / Real.sqrt a)) * M < 1 := by
    apply lt_of_le_of_lt _ hsmall
    gcongr
    exact min_le_left _ _
  have hEq (z : ℝ → E) (hz : Continuous z)
      (hzE : ∀ q ∈ Set.Icc r T, z q = S (q - r) (z r) + ∫ s in r..q, K (q - s) (z s) (z s))
      (s : Set.Icc (0 : ℝ) d) :
      shift z hz s = S s (z r) + ∫ b in 0..(s : ℝ), K ((s : ℝ) - b)
        (Set.IccExtend hd.le (shift z hz) b) (Set.IccExtend hd.le (shift z hz) b) := by
    have hsT : r + (s : ℝ) ∈ Set.Icc r T :=
      ⟨le_add_of_nonneg_right s.property.1, (hshift s).2⟩
    change z (r + (s : ℝ)) = _
    rw [hzE _ hsT, add_sub_cancel_left]
    congr 1
    have htranslate := intervalIntegral.integral_comp_add_left
      (fun q => K (r + (s : ℝ) - q) (z q) (z q)) (a := 0) (b := s) r
    rw [add_zero] at htranslate
    rw [← htranslate]
    apply intervalIntegral.integral_congr
    intro b hb
    rw [Set.uIcc_of_le s.property.1] at hb
    have hbd : b ∈ Set.Icc 0 d := ⟨hb.1, hb.2.trans s.property.2⟩
    dsimp only
    rw [Set.IccExtend_of_mem hd.le (shift z hz) hbd]
    change K (r + (s : ℝ) - (r + b)) (z (r + b)) (z (r + b)) =
      K ((s : ℝ) - b) (z (r + b)) (z (r + b))
    rw [show r + (s : ℝ) - (r + b) = (s : ℝ) - b by ring]
  have hzu := hEq u hu (huE r hrT)
  have hzv := hEq v hv (hvE r hrT)
  have hsame := eq_mild_paths_of_short_interval ha hd.le hC hM hstep K hK hKnorm
    (fun s => S s (u r)) (hnorm u hu huM) (hnorm v hv hvM) hzu
      (fun s => by rw [← hr.2] at hzv; exact hzv s)
  have hlast : u (r + d) = v (r + d) :=
    congrArg (fun z : C(Set.Icc (0 : ℝ) d, E) => z ⟨d, hd.le, le_rfl⟩) hsame
  have hmem : r + d ∈ agree := ⟨⟨add_nonneg hrT.1 hd.le, hreach⟩, hlast⟩
  exact (not_le_of_gt (lt_add_of_pos_right r hd)) (hgreat hmem)

/-- In dimension at least two, a bounded integrable Fourier amplitude
has a finite inverse-frequency norm, including in dimension two. -/
theorem integrable_norm_div_frequency {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E]
    (hd : 1 < Module.finrank ℝ V) {f : V → E} (hf : Integrable f volume)
    {M : ℝ} (hb : ∀ x ∈ Metric.ball (0 : V) 1, ‖f x‖ ≤ M) :
    Integrable (fun x => ‖f x‖ / ‖x‖) volume := by
  let g (x : V) := ‖f x‖ / ‖x‖
  have hm : AEStronglyMeasurable g volume := by
    have h := hf.aestronglyMeasurable.norm.aemeasurable.div continuous_norm.measurable.aemeasurable
    exact h.aestronglyMeasurable
  have hsmall : IntegrableOn g (Metric.ball (0 : V) 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow hd.le (α := 1) (C := M)
      (by exact_mod_cast hd) ?_ hm
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    change ‖‖f x‖ / ‖x‖‖ ≤ M * ‖x‖ ^ (-(1 : ℝ))
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.rpow_neg (norm_nonneg _), Real.rpow_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hb x hx) (inv_nonneg.mpr (norm_nonneg _))
  have hlarge : IntegrableOn g (Metric.ball (0 : V) 1)ᶜ volume := by
    apply hf.norm.integrableOn.mono' hm.restrict
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
    have hx' : 1 ≤ ‖x‖ := by
      simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hx
    change ‖‖f x‖ / ‖x‖‖ ≤ ‖f x‖
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact div_le_self (norm_nonneg _) hx'
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : V) 1)]
  exact integrableOn_union.mpr ⟨hsmall, hlarge⟩

theorem integrable_schwartz_inverse_fourier_mass {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hd : 1 < Module.finrank ℝ V) (a : 𝓢(V, E)) :
    Integrable (fun x => ‖(SchwartzMap.fourierTransformCLM ℝ a) x‖ / ‖x‖) volume :=
  integrable_norm_div_frequency hd (SchwartzMap.fourierTransformCLM ℝ a).integrable
    (fun x _ => SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.fourierTransformCLM ℝ a) x)

/-- A Bochner integral of L¹ classes has the pointwise Fubini representative
when the chosen representatives are jointly integrable. -/
theorem integral_L1_ae_eq_integral_fiber {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {F : X → Lp E 1 ν} {f : X → Y → E} (hF : Integrable F μ)
    (hf : Integrable (Function.uncurry f) (μ.prod ν))
    (hrep : ∀ᵐ x ∂μ, (F x : Y → E) =ᵐ[ν] f x) :
    (((∫ x, F x ∂μ) : Lp E 1 ν) : Y → E) =ᵐ[ν] fun y => ∫ x, f x y ∂μ := by
  let Z := ∫ x, F x ∂μ
  apply Integrable.ae_eq_of_forall_setIntegral_eq (f := (Z : Y → E))
    (g := fun y => ∫ x, f x y ∂μ)
  · exact L1.integrable_coeFn Z
  · exact hf.integral_prod_right
  · intro s hs _
    let R : Lp E 1 ν →L[ℝ] E :=
      L1.integralCLM.comp (LpToLpRestrictCLM Y E ℝ ν 1 s)
    have hR (v : Lp E 1 ν) : R v = ∫ y in s, v y ∂ν := by
      change L1.integralCLM (LpToLpRestrictCLM Y E ℝ ν 1 s v) = _
      rw [← L1.integral_eq, L1.integral_eq_integral]
      exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s v)
    rw [← hR Z, show Z = ∫ x, F x ∂μ from rfl, ← R.integral_comp_comm hF]
    have hrestr : Integrable (Function.uncurry f) (μ.prod (ν.restrict s)) :=
      hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    rw [← integral_integral_swap hrestr]
    apply integral_congr_ae
    filter_upwards [hrep] with x hx
    rw [hR]
    exact integral_congr_ae (ae_restrict_of_ae hx)

/-- On a finite measure space the natural inclusion from L² to L¹ is
continuous and retains the underlying almost-everywhere representative. -/
noncomputable def finiteMeasure_L2_to_L1 {V E : Type*} [MeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure V} [IsFiniteMeasure μ] :
    Lp E 2 μ →L[ℝ] Lp E 1 μ := by
  let Q (u : Lp E 2 μ) : Lp E 1 μ :=
    ((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp u
  have hQ (u : Lp E 2 μ) : (Q u : V → E) =ᵐ[μ] u :=
    ((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp
  let L : Lp E 2 μ →ₗ[ℝ] Lp E 1 μ :=
    { toFun := Q
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [hQ (u + v), hQ u, hQ v, Lp.coeFn_add u v, Lp.coeFn_add (Q u) (Q v)]
          with x h h₁ h₂ huv hq
        rw [h, huv, hq, Pi.add_apply, Pi.add_apply, h₁, h₂]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [hQ (c • u), hQ u, Lp.coeFn_smul c u, Lp.coeFn_smul c (Q u)]
          with x h h₁ hu hq
        rw [RingHom.id_apply, h, hu, hq, Pi.smul_apply, Pi.smul_apply, h₁] }
  refine L.mkContinuous ((μ Set.univ) ^ (1 / 2 : ℝ)).toReal (fun u => ?_)
  change ‖Q u‖ ≤ ((μ Set.univ) ^ (1 / 2 : ℝ)).toReal * ‖u‖
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp u).aestronglyMeasurable
  norm_num at h
  have hfin : eLpNorm (u : V → E) 2 μ * (μ Set.univ) ^ (1 / 2 : ℝ) ≠ ⊤ := by
    exact (ENNReal.mul_lt_top (Lp.eLpNorm_ne_top u).lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ))).ne
  have hreal := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ← Lp.norm_def u] at hreal
  rw [Lp.norm_def (Q u), eLpNorm_congr_ae (hQ u), mul_comm]
  exact hreal

theorem finiteMeasure_L2_to_L1_ae_eq {V E : Type*} [MeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure V} [IsFiniteMeasure μ]
    (u : Lp E 2 μ) :
    (finiteMeasure_L2_to_L1 u : V → E) =ᵐ[μ] u :=
  ((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp

/-- The L²-valued Bochner integral agrees almost everywhere with the
frequency-fiber integral if the representatives are jointly integrable
on every finite-measure frequency set. -/
theorem integral_L2_ae_eq_integral_fiber {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {F : X → Lp E 2 ν} {f : X → Y → E} (hF : Integrable F μ)
    (hf : ∀ s : Set Y, MeasurableSet s → ν s < ⊤ →
      Integrable (Function.uncurry f) (μ.prod (ν.restrict s)))
    (hrep : ∀ᵐ x ∂μ, (F x : Y → E) =ᵐ[ν] f x) :
    (((∫ x, F x ∂μ) : Lp E 2 ν) : Y → E) =ᵐ[ν] fun y => ∫ x, f x y ∂μ := by
  let Z := ∫ x, F x ∂μ
  have hlocal (s : Set Y) (hs : MeasurableSet s) (hν : ν s < ⊤) :
      (Z : Y → E) =ᵐ[ν.restrict s] fun y => ∫ x, f x y ∂μ := by
    letI : IsFiniteMeasure (ν.restrict s) := ⟨by simpa using hν⟩
    let J : Lp E 2 ν →L[ℝ] Lp E 1 (ν.restrict s) :=
      finiteMeasure_L2_to_L1.comp (LpToLpRestrictCLM Y E ℝ ν 2 s)
    have hJ (u : Lp E 2 ν) : (J u : Y → E) =ᵐ[ν.restrict s] u :=
      (finiteMeasure_L2_to_L1_ae_eq (LpToLpRestrictCLM Y E ℝ ν 2 s u)).trans
        (LpToLpRestrictCLM_coeFn ℝ s u)
    have hJF : Integrable (fun x => J (F x)) μ := J.integrable_comp hF
    have hJrep : ∀ᵐ x ∂μ, (J (F x) : Y → E) =ᵐ[ν.restrict s] f x := by
      filter_upwards [hrep] with x hx
      exact (hJ (F x)).trans (ae_restrict_of_ae hx)
    have h := integral_L1_ae_eq_integral_fiber hJF (hf s hs hν) hJrep
    have hcomm : (∫ x, J (F x) ∂μ) = J Z := J.integral_comp_comm hF
    rw [hcomm] at h
    exact (hJ Z).symm.trans h
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s _ hν
    letI : IsFiniteMeasure (ν.restrict s) := ⟨by simpa using hν⟩
    exact memLp_one_iff_integrable.mp (((Lp.memLp Z).restrict s).mono_exponent (by norm_num))
  · intro s hs hν
    exact (hf s hs hν).integral_prod_right
  · intro s hs hν
    exact integral_congr_ae (hlocal s hs hν)

/-- Evaluating a simple function of L² classes gives a jointly measurable
representative, because each time fiber selects one of finitely many classes. -/
theorem measurable_uncurry_simple_L2 {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure Y} (F : SimpleFunc X (Lp E 2 ν)) :
    Measurable (fun z : X × Y => F z.1 z.2) := by
  classical
  intro s hs
  have heq : (fun z : X × Y => F z.1 z.2) ⁻¹' s =
      ⋃ u : Set.range F, (F ⁻¹' {(u : Lp E 2 ν)}).prod ((u : Lp E 2 ν) ⁻¹' s) := by
    ext z
    constructor
    · intro hz
      exact Set.mem_iUnion.mpr ⟨⟨F z.1, ⟨z.1, rfl⟩⟩, ⟨rfl, hz⟩⟩
    · intro hz
      obtain ⟨u, h₁, h₂⟩ := Set.mem_iUnion.mp hz
      change F z.1 = (u : Lp E 2 ν) at h₁
      change F z.1 z.2 ∈ s
      rw [h₁]
      exact h₂
  rw [heq]
  haveI : Finite (Set.range F) := F.finite_range
  exact MeasurableSet.iUnion fun u =>
    (F.measurableSet_fiber u).prod ((Lp.stronglyMeasurable (u : Lp E 2 ν)).measurable hs)

/-- The joint L² square mass of a lifted simple function is exactly the
time integral of the squares of the norms of its frequency classes. -/
theorem lintegral_uncurry_simple_L2_sq {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (F : SimpleFunc X (Lp E 2 ν)) :
    (∫⁻ z : X × Y, ‖F z.1 z.2‖ₑ ^ (2 : ℕ) ∂(μ.prod ν)) =
      ∫⁻ x, ‖F x‖ₑ ^ (2 : ℕ) ∂μ := by
  rw [lintegral_prod _ ((measurable_uncurry_simple_L2 F).enorm.pow_const _).aemeasurable]
  apply lintegral_congr
  intro x
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- A sequence of jointly measurable functions admits a common measurable
limit selector at every point where the sequence converges. -/
theorem exists_measurable_limit_selector {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {F : ℕ → X → E} (hF : ∀ n, Measurable (F n)) :
    ∃ G : X → E, Measurable G ∧ ∀ x l,
      Tendsto (fun n => F n x) atTop (𝓝 l) → G x = l := by
  classical
  let S := {x : X | CauchySeq (fun n => F n x)}
  have hS : MeasurableSet S := by
    have he : S = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ n : ℕ,
        {x | N ≤ m → N ≤ n → dist (F m x) (F n x) < 1 / ((k : ℝ) + 1)} := by
      ext x
      simp only [S, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · intro hx k
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (1 / ((k : ℝ) + 1)) (by positivity)
        exact ⟨N, fun m n hm hn => hN m hm n hn⟩
      · intro hx
        refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := hx k
        exact ⟨N, fun m hm n hn => (hN m n hm hn).trans hk⟩
    rw [he]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => ?_
    by_cases hm : N ≤ m
    · by_cases hn : N ≤ n
      · simpa only [hm, hn, true_implies] using
          measurableSet_lt ((hF m).dist (hF n)) (measurable_const (a := 1 / ((k : ℝ) + 1)))
      · simp [hn]
    · simp [hm]
  let G (x : X) := if hx : x ∈ S then (cauchySeq_tendsto_of_complete hx).choose else 0
  have hh (x : X) (hx : x ∈ S) : Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
    rw [show G x = _ from dif_pos hx]
    exact (cauchySeq_tendsto_of_complete hx).choose_spec
  refine ⟨G, ?_, ?_⟩
  · apply measurable_of_tendsto_metrizable (f := fun n => S.indicator (F n))
      (fun n => (hF n).indicator hS)
    apply tendsto_pi_nhds.mpr
    intro x
    by_cases hx : x ∈ S
    · simpa only [Set.indicator_of_mem hx] using hh x hx
    · simp only [Set.indicator_of_notMem hx, G, dif_neg hx]
      exact tendsto_const_nhds
  · intro x l hl
    have hx : x ∈ S := hl.cauchySeq
    exact tendsto_nhds_unique (hh x hx) hl

/-- A measurable path with relatively compact range admits finite-valued
measurable approximations with arbitrarily small uniform error. -/
theorem exists_simpleFunc_dist_lt_of_isCompact {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {F : X → E} (hF : Measurable F) {S : Set E} (hS : IsCompact S)
    (hmem : ∀ x, F x ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : SimpleFunc X E, ∀ x, dist (G x) (F x) < ε := by
  classical
  have hcover : S ⊆ ⋃ y : E, Metric.ball y ε := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε⟩
  obtain ⟨b, hb⟩ := hS.elim_finite_subcover (fun y : E => Metric.ball y ε)
    (fun _ => Metric.isOpen_ball) hcover
  let e := Fintype.equivFin ↥b
  let c (n : ℕ) : E := if hn : n < Fintype.card ↥b then (e.symm ⟨n, hn⟩ : ↥b) else 0
  refine ⟨(SimpleFunc.nearestPt c (Fintype.card ↥b)).comp F hF, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hb (hmem x))
  obtain ⟨hyb, hxy⟩ := Set.mem_iUnion.mp hy
  let n := e ⟨y, hyb⟩
  have hc : c n = y := by
    dsimp only [c]
    rw [dif_pos n.isLt]
    change (e.symm (e ⟨y, hyb⟩) : E) = y
    rw [e.symm_apply_apply]
  have hdist : edist (SimpleFunc.nearestPt c (Fintype.card ↥b) (F x)) (F x) <
      ENNReal.ofReal ε := by
    apply (SimpleFunc.edist_nearestPt_le c (F x) n.isLt.le).trans_lt
    rw [hc, edist_comm]
    exact edist_lt_ofReal.mpr (Metric.mem_ball.mp hxy)
  exact edist_lt_ofReal.mp hdist

/-- Continuous paths on a compact parameter space have a jointly measurable
L² representative that agrees with the path in every individual slice. -/
theorem exists_measurable_L2_path_rep {X Y E : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y]
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {ν : Measure Y}
    {U : X → Lp E 2 ν} (hU : Continuous U) :
    ∃ G : X × Y → E, Measurable G ∧ ∀ t : X, (U t : Y → E) =ᵐ[ν] fun y => G (t, y) := by
  letI : MeasurableSpace (Lp E 2 ν) := borel (Lp E 2 ν)
  letI : BorelSpace (Lp E 2 ν) := ⟨rfl⟩
  let ε (n : ℕ) : ℝ := (1 / 2) ^ n
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hmono {N n : ℕ} (hN : N ≤ n) : ε n ≤ ε N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    dsimp [ε]
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  choose F hF using fun n => exists_simpleFunc_dist_lt_of_isCompact hU.measurable
    (isCompact_range hU) (fun t => Set.mem_range_self t) (hε n)
  obtain ⟨G, hG, hlim⟩ := exists_measurable_limit_selector
    (fun n => measurable_uncurry_simple_L2 (F n))
  refine ⟨G, hG, ?_⟩
  intro t
  let f (n : ℕ) : Y → E := F n t
  let g (y : Y) := G (t, y)
  let B (n : ℕ) : ℝ≥0∞ := 2 * (1 / 2) ^ n
  have hB : ∑' n, B n ≠ ⊤ := by
    dsimp only [B]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    norm_num
  have hmeas (n : ℕ) : AEStronglyMeasurable (f n) ν := (Lp.memLp (F n t)).1
  have hd (P Q : Lp E 2 ν) : eLpNorm ((P : Y → E) - (Q : Y → E)) 2 ν =
      ENNReal.ofReal (dist P Q) := by
    rw [← edist_dist, Lp.edist_def]
  have hc (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) : eLpNorm (f n - f m) 2 ν < B N := by
    change eLpNorm ((F n t : Y → E) - (F m t : Y → E)) 2 ν < B N
    rw [hd]
    have hlt : dist (F n t) (F m t) < 2 * ε N := by
      have htri := dist_triangle (F n t) (U t) (F m t)
      rw [dist_comm (U t) (F m t)] at htri
      linarith [hF n t, hF m t, hmono hn, hmono hm]
    have hb : B N = ENNReal.ofReal (2 * ε N) := by
      dsimp [B, ε]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [hb]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt
  have hpoint : ∀ᵐ y ∂ν, Tendsto (fun n => f n y) atTop (𝓝 (g y)) := by
    filter_upwards [Lp.ae_tendsto_of_cauchy_eLpNorm hmeas (by norm_num) hB hc] with y hy
    obtain ⟨l, hl⟩ := hy
    have he : G (t, y) = l := hlim (t, y) l hl
    simpa only [g, he] using hl
  have hNg := Lp.cauchy_tendsto_of_tendsto hmeas g hB hc hpoint
  have hNu : Tendsto (fun n => eLpNorm (f n - (U t : Y → E)) 2 ν) atTop (𝓝 0) := by
    have hεt : Tendsto ε atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hdist : Tendsto (fun n => dist (F n t) (U t)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun n => (hF n t).le) hεt
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdist
    simpa only [f, hd, Function.comp_def, ENNReal.ofReal_zero] using h
  have hgm : AEStronglyMeasurable g ν :=
    (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hzero : eLpNorm ((U t : Y → E) - g) 2 ν ≤ 0 := by
    have hi (n : ℕ) : eLpNorm ((U t : Y → E) - g) 2 ν ≤
        eLpNorm (f n - (U t : Y → E)) 2 ν + eLpNorm (f n - g) 2 ν := by
      have he : (U t : Y → E) - g = (f n - g) - (f n - (U t : Y → E)) := by abel
      rw [he, add_comm]
      exact eLpNorm_sub_le ((hmeas n).sub hgm) ((hmeas n).sub (Lp.memLp (U t)).1) (by norm_num)
    have h := hNu.add hNg
    rw [zero_add] at h
    exact le_of_tendsto_of_tendsto tendsto_const_nhds h (Eventually.of_forall hi)
  exact (sub_ae_eq_zero _ _).mp ((eLpNorm_eq_zero_iff ((Lp.memLp (U t)).1.sub hgm)
    (by norm_num)).mp (le_antisymm hzero bot_le))

/-- Joint measurability and integrability of the L²-valued curve already
imply the local product integrability needed for its frequency formula. -/
theorem integral_L2_ae_eq_integral_fiber_of_stronglyMeasurable {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {F : X → Lp E 2 ν} {f : X → Y → E} (hF : Integrable F μ)
    (hf : StronglyMeasurable (Function.uncurry f))
    (hrep : ∀ᵐ x ∂μ, (F x : Y → E) =ᵐ[ν] f x) :
    (((∫ x, F x ∂μ) : Lp E 2 ν) : Y → E) =ᵐ[ν] fun y => ∫ x, f x y ∂μ := by
  apply integral_L2_ae_eq_integral_fiber hF ?_ hrep
  intro s hs hν
  letI : IsFiniteMeasure (ν.restrict s) := ⟨by simpa using hν⟩
  let J : Lp E 2 ν →L[ℝ] Lp E 1 (ν.restrict s) :=
    finiteMeasure_L2_to_L1.comp (LpToLpRestrictCLM Y E ℝ ν 2 s)
  have hJ (u : Lp E 2 ν) : (J u : Y → E) =ᵐ[ν.restrict s] u :=
    (finiteMeasure_L2_to_L1_ae_eq (LpToLpRestrictCLM Y E ℝ ν 2 s u)).trans
      (LpToLpRestrictCLM_coeFn ℝ s u)
  have hJrep : ∀ᵐ x ∂μ, (J (F x) : Y → E) =ᵐ[ν.restrict s] f x := by
    filter_upwards [hrep] with x hx
    exact (hJ (F x)).trans (ae_restrict_of_ae hx)
  apply (integrable_prod_iff hf.aestronglyMeasurable).2
  constructor
  · filter_upwards [hJrep] with x hx
    exact (L1.integrable_coeFn (J (F x))).congr hx
  · apply (J.integrable_comp hF).norm.congr
    filter_upwards [hJrep] with x hx
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (hx.fun_comp norm)

/-- The nonlinear Fourier coefficient is jointly measurable for a
jointly measurable time-frequency representative. -/
theorem measurable_euclideanFourierDivergence_path {X V E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure V) [SFinite μ] {frequency : V → E} (hfreq : Measurable frequency)
    {f g : X × V → E} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z : X × V => euclideanFourierDivergence μ frequency
      (fun y => f (z.1, y)) (fun y => g (z.1, y)) z.2) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  have ht : Measurable (fun z : (X × V) × V => z.1.1) :=
    measurable_fst.comp measurable_fst
  have hx : Measurable (fun z : (X × V) × V => z.1.2) :=
    measurable_snd.comp measurable_fst
  have hi : Measurable (fun z : (X × V) × V => inner ℂ (frequency z.1.2) (f (z.1.1, z.2))) :=
    (continuous_inner (𝕜 := ℂ)).measurable.comp
      ((hfreq.comp hx).prodMk (hf.comp (ht.prodMk measurable_snd)))
  have hj : Measurable (fun z : (X × V) × V => g (z.1.1, z.1.2 - z.2)) :=
    hg.comp (ht.prodMk (hx.sub measurable_snd))
  exact (hi.smul hj).stronglyMeasurable

theorem measurable_euclideanLeray {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {frequency f : X → E}
    (hfreq : Measurable frequency) (hf : Measurable f) :
    Measurable (fun x => euclideanLeray (frequency x) (f x)) := by
  have hi : Measurable (fun x => inner ℂ (frequency x) (f x)) :=
    (continuous_inner (𝕜 := ℂ)).measurable.comp (hfreq.prodMk hf)
  have hd : Measurable (fun x => ((‖frequency x‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hfreq.norm.pow_const _)
  exact hf.sub ((hi.div hd).smul hfreq)

/-- The Euclidean mild equation holds on almost every Fourier frequency at
each prescribed time, with a jointly measurable velocity representative. -/
theorem exists_euclidean_mild_frequency_rep {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) {m : ℕ} {a T : ℝ} (ha : 0 < a)
    (hT : 0 ≤ T) (σ : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (initial : Lp E 2 (volume : Measure V))
    (U : C(Set.Icc (0 : ℝ) T, Lp E 2 (volume : Measure V)))
    (K : ℝ → Lp E 2 (volume : Measure V) →L[ℝ] Lp E 2 (volume : Measure V) →L[ℝ]
      Lp E 2 (volume : Measure V))
    (hK : ContinuousOn K (Set.Ioi 0))
    (hKn : ∀ s > 0, ∀ Y Z, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹)
    (hKrep : ∀ t > 0, ∀ Y Z, (K t Y Z : V → E) =ᵐ[volume] fun x =>
      Real.exp (-(a * t * ‖x‖ ^ 2)) • (σ • euclideanLeray (frequency x)
        (((1 + ‖x‖) ^ m : ℝ) • euclideanFourierDivergence volume frequency
          (fun y => (((1 + ‖y‖) ^ m : ℝ))⁻¹ • Y y)
          (fun y => (((1 + ‖y‖) ^ m : ℝ))⁻¹ • Z y) x)))
    (hU : ∀ t : Set.Icc (0 : ℝ) T, U t = heatL2 (a * t) initial +
      ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT U s) (Set.IccExtend hT U s)) :
    let w (x : V) := (1 + ‖x‖) ^ m
    ∃ f : ℝ × V → E, Measurable f ∧
      (∀ s : ℝ, (fun x => (w x)⁻¹ • Set.IccExtend hT U s x) =ᵐ[volume] fun x => f (s, x)) ∧
      ∀ t : Set.Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure V),
        f (t, x) = Real.exp (-(a * (t : ℝ) * ‖x‖ ^ 2)) • ((w x)⁻¹ • initial x) +
          ∫ s in 0..(t : ℝ), Real.exp (-(a * ((t : ℝ) - s) * ‖x‖ ^ 2)) •
            (σ • euclideanLeray (frequency x) (euclideanFourierDivergence volume frequency
              (fun y => f (s, y)) (fun y => f (s, y)) x)) := by
  dsimp only
  let w (x : V) := (1 + ‖x‖) ^ m
  let u := Set.IccExtend hT U
  have hu : Continuous u := continuous_IccExtend_iff.mpr U.continuous
  obtain ⟨G, hG, hGrep⟩ := exists_measurable_L2_path_rep U.continuous
  let clamp (s : ℝ) : Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT s
  have hclamp : Measurable clamp := (continuous_projIcc : Continuous clamp).measurable
  let f (z : ℝ × V) := (w z.2)⁻¹ • G (clamp z.1, z.2)
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hf : Measurable f :=
    (hw.inv.comp measurable_snd).smul (hG.comp ((hclamp.comp measurable_fst).prodMk measurable_snd))
  have hrep (s : ℝ) : (fun x => (w x)⁻¹ • u s x) =ᵐ[volume] fun x => f (s, x) := by
    filter_upwards [hGrep (clamp s)] with x hx
    change (w x)⁻¹ • U (clamp s) x = (w x)⁻¹ • G (clamp s, x)
    rw [hx]
  refine ⟨f, hf, hrep, ?_⟩
  intro t
  let P (z : ℝ × V) := euclideanLeray (frequency z.2)
    (euclideanFourierDivergence volume frequency (fun y => f (z.1, y)) (fun y => f (z.1, y)) z.2)
  have hP : Measurable P := measurable_euclideanLeray (hfreq.comp measurable_snd)
    (measurable_euclideanFourierDivergence_path volume hfreq hf hf)
  let μ := volume.restrict (Set.Ioc 0 (t : ℝ))
  let F (s : ℝ) := K ((t : ℝ) - s) (u s) (u s)
  let k (s : ℝ) (x : V) := Real.exp (-(a * ((t : ℝ) - s) * ‖x‖ ^ 2))
  let N (s : ℝ) (x : V) := k s x • (σ • P (s, x))
  have hk : Measurable (Function.uncurry k) := by dsimp [Function.uncurry, k]; fun_prop
  have hN : Measurable (Function.uncurry N) := hk.smul (measurable_const.smul hP)
  have hW : Measurable (Function.uncurry (fun s x => w x • N s x)) :=
    (hw.comp measurable_snd).smul hN
  have hm : AEStronglyMeasurable F μ := by
    unfold μ
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have hc : ContinuousOn (fun s => K ((t : ℝ) - s)) (Set.Ioo 0 t) :=
      hK.comp (continuous_const.sub continuous_id).continuousOn (fun _ hs => sub_pos.mpr hs.2)
    exact ((hc.clm_apply hu.continuousOn).clm_apply hu.continuousOn).aestronglyMeasurable
      measurableSet_Ioo
  have hi : Integrable F μ := by
    apply (heatDuhamel_norm_le (M := C * ‖U‖ * ‖U‖) ha t.property.1 (by positivity) hm ?_).1.1
    intro s hs
    have hs' : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
    have hb : ‖u s‖ ≤ ‖U‖ := by
      change ‖Set.IccExtend hT U s‖ ≤ ‖U‖
      rw [Set.IccExtend_of_mem hT U hs']
      exact ContinuousMap.norm_coe_le_norm U ⟨s, hs'⟩
    exact (hKn _ (sub_pos.mpr hs.2) _ _).trans (by gcongr)
  have hF : ∀ᵐ s ∂μ, (F s : V → E) =ᵐ[volume] fun x => w x • N s x := by
    unfold μ
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    filter_upwards [hKrep ((t : ℝ) - s) (sub_pos.mpr hs.2) (u s) (u s)] with x hx
    change (F s : V → E) x = _
    rw [hx, euclideanFourierDivergence_congr volume frequency (hrep s) (hrep s)]
    have hleray (z : E) :
        euclideanLeray (frequency x) (w x • z) = w x • euclideanLeray (frequency x) z := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (w x) z,
        RCLike.real_smul_eq_coe_smul (K := ℂ) (w x) (euclideanLeray (frequency x) z)]
      exact euclideanLeray_real_smul (frequency x) z (w x)
    unfold N P
    change k s x • (σ • euclideanLeray (frequency x) (w x • _)) = _
    rw [hleray, smul_comm σ (w x), smul_comm (k s x) (w x)]
  have he := integral_L2_ae_eq_integral_fiber_of_stronglyMeasurable hi hW.stronglyMeasurable hF
  have hUeq : U t = heatL2 (a * t) initial + ∫ s, F s ∂μ := by
    rw [hU t, intervalIntegral.integral_of_le t.property.1]
  have hUrep (x : V) : u t x = U t x := by
    change Set.IccExtend hT U (t : ℝ) x = U t x
    rw [Set.IccExtend_of_mem hT U t.property]
  filter_upwards [(hrep (t : ℝ)).symm, he, heatL2_ae_eq (a * t) initial,
    Lp.coeFn_add (heatL2 (a * t) initial) (∫ s, F s ∂μ)] with x hx hI hheat hsum
  rw [hx, hUrep, hUeq, hsum, Pi.add_apply, hheat, hI, max_eq_left (mul_nonneg ha.le t.property.1),
    smul_add, smul_comm ((w x)⁻¹) (Real.exp (-(a * (t : ℝ) * ‖x‖ ^ 2))), integral_smul]
  have hcancel : (w x)⁻¹ * w x = 1 := inv_mul_cancel₀ (by dsimp [w]; positivity)
  simp_rw [smul_smul, hcancel, one_smul]
  rw [intervalIntegral.integral_of_le t.property.1]

private theorem euclidean_duhamel_majorants {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hr : ∀ x, ‖frequency x‖ = ‖x‖)
    {a T : ℝ} (σ : ℂ)
    (f : ℝ × V → E) (hf : Measurable f)
    (h₂ : ∀ t, MemLp (fun x => f (t, x)) 2 (volume : Measure V))
    (hD : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂(volume : Measure V),
      f (t, x) = Real.exp (-(a * ‖x‖ ^ 2 * t)) • f (0, x) +
        ∫ s in 0..t, Real.exp (a * ‖x‖ ^ 2 * (s - t)) •
          (σ • euclideanLeray (frequency x) (euclideanFourierDivergence volume frequency
            (fun y => f (s, y)) (fun y => f (s, y)) x))) :
    ∃ G : ℝ × V → ℝ≥0∞, Measurable G ∧
      (∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂(volume : Measure V), ‖f (t, x)‖ₑ ≤
        ENNReal.ofReal (Real.exp (-(a * ‖x‖ ^ 2 * t))) * ‖f (0, x)‖ₑ +
        ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (Real.exp (a * ‖x‖ ^ 2 * (s - t))) * G (s, x)) ∧
      ∀ t x, G (t, x) ≤ (‖σ‖ₑ * ∫⁻ y, ‖f (t, y)‖ₑ * ‖f (t, x - y)‖ₑ) * ‖x‖ₑ := by
  let P (z : ℝ × V) := σ • euclideanLeray (frequency z.2)
    (euclideanFourierDivergence volume frequency
      (fun y => f (z.1, y)) (fun y => f (z.1, y)) z.2)
  have hP : Measurable P := measurable_const.smul
    (measurable_euclideanLeray (hfreq.comp measurable_snd)
      (measurable_euclideanFourierDivergence_path volume hfreq hf hf))
  simp only [← ofReal_norm]
  refine ⟨fun z => ENNReal.ofReal ‖P z‖, hP.norm.ennreal_ofReal, ?_, ?_⟩
  · intro t ht
    filter_upwards [hD t ht] with x hx
    let k (s : ℝ) := Real.exp (a * ‖x‖ ^ 2 * (s - t))
    have hb : ‖∫ s in 0..t, k s • P (s, x)‖ ≤ ∫ s in 0..t, k s * ‖P (s, x)‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, k] using
        (intervalIntegral.norm_integral_le_integral_norm
          (f := fun s => k s • P (s, x)) ht.1)
    have hnonneg : ∀ s, 0 ≤ k s * ‖P (s, x)‖ :=
      fun s => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hI : ENNReal.ofReal (∫ s in 0..t, k s * ‖P (s, x)‖) ≤
        ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (k s) * ENNReal.ofReal ‖P (s, x)‖ := by
      rw [intervalIntegral.integral_of_le ht.1]
      by_cases hi : IntegrableOn (fun s => k s * ‖P (s, x)‖) (Set.Ioc 0 t)
      · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnonneg)]
        exact le_of_eq (lintegral_congr fun s => ENNReal.ofReal_mul (Real.exp_pos _).le)
      · simp [integral_undef hi]
    rw [hx]
    have hn := ENNReal.ofReal_le_ofReal (norm_add_le
      (Real.exp (-(a * ‖x‖ ^ 2 * t)) • f (0, x)) (∫ s in 0..t, k s • P (s, x)))
    refine hn.trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact add_le_add_right ((ENNReal.ofReal_le_ofReal hb).trans hI) _
  · intro t x
    have hc := norm_projectedFourierDivergence_le_convolution volume frequency (h₂ t) (h₂ t) x
    rw [hr x] at hc
    have hi := integrable_convolutionAmplitude volume (h₂ t) (h₂ t) x
    have he := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc (norm_nonneg σ))
    change ENNReal.ofReal (‖σ‖ * _) ≤ _ at he
    simp only [ENNReal.ofReal_mul (norm_nonneg σ), ENNReal.ofReal_mul (norm_nonneg x)] at he
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _))] at he
    simp_rw [ENNReal.ofReal_mul (norm_nonneg _)] at he
    dsimp only [P]
    rw [norm_smul, ENNReal.ofReal_mul (norm_nonneg σ)]
    exact he.trans_eq (by simpa only [← mul_assoc] using
      (mul_right_comm (ENNReal.ofReal ‖σ‖) (ENNReal.ofReal ‖x‖)
        (∫⁻ y, ENNReal.ofReal ‖f (t, y)‖ * ENNReal.ofReal ‖f (t, x - y)‖)))

/-- The Euclidean Fourier Duhamel equation controls inverse mass and
dissipation through the squared Fourier L¹ mass. -/
theorem euclidean_inverseNorm_energy {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hr : ∀ x, ‖frequency x‖ = ‖x‖)
    {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (σ : ℂ)
    (f : ℝ × V → E) (hf : Measurable f)
    (h₂ : ∀ t, MemLp (fun x => f (t, x)) 2 (volume : Measure V))
    (hD : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂(volume : Measure V),
      f (t, x) = Real.exp (-(a * ‖x‖ ^ 2 * t)) • f (0, x) +
        ∫ s in 0..t, Real.exp (a * ‖x‖ ^ 2 * (s - t)) •
          (σ • euclideanLeray (frequency x) (euclideanFourierDivergence volume frequency
            (fun y => f (s, y)) (fun y => f (s, y)) x))) :
    (∫⁻ x, ‖f (T, x)‖ₑ / ‖x‖ₑ) +
      ENNReal.ofReal a * (∫⁻ t in Set.Ioc 0 T, ∫⁻ x, ‖x‖ₑ * ‖f (t, x)‖ₑ) ≤
    (∫⁻ x, ‖f (0, x)‖ₑ / ‖x‖ₑ) +
      ‖σ‖ₑ * (∫⁻ t in Set.Ioc 0 T, (∫⁻ x, ‖f (t, x)‖ₑ) ^ 2) := by
  obtain ⟨G, hG, hmode, hforce⟩ := euclidean_duhamel_majorants hfreq hr σ f hf h₂ hD
  simpa only [ofReal_norm] using inverseNorm_energy_of_ae_duhamel_convolution volume ha hT
    measurable_norm norm_nonneg (fun z => ‖f z‖ₑ) G hf.enorm hG ‖σ‖ₑ hmode
    (by simpa only [ofReal_norm] using hforce)

/-- The projected Euclidean Duhamel equation satisfies the weighted energy inequality. -/
theorem euclidean_weighted_energy {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hr : ∀ x, ‖frequency x‖ = ‖x‖)
    {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) (σ : ℂ) (m : ℕ)
    (f : ℝ × V → E) (hf : Measurable f)
    (h₂ : ∀ t, MemLp (fun x => f (t, x)) 2 (volume : Measure V))
    (hD : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂(volume : Measure V),
      f (t, x) = Real.exp (-(a * ‖x‖ ^ 2 * t)) • f (0, x) +
        ∫ s in 0..t, Real.exp (a * ‖x‖ ^ 2 * (s - t)) •
          (σ • euclideanLeray (frequency x) (euclideanFourierDivergence volume frequency
            (fun y => f (s, y)) (fun y => f (s, y)) x))) :
    let w (x : V) := ENNReal.ofReal ((1 + ‖x‖) ^ m)
    let energy (t : ℝ) := ∫⁻ x, (w x * ‖f (t, x)‖ₑ) ^ 2
    energy T ≤ 4 * (energy 0 + ENNReal.ofReal ((2 * a)⁻¹) *
      ((‖σ‖ₑ * (ENNReal.ofReal ((2 : ℝ) ^ m) * 2)) ^ 2 *
        ∫⁻ s in Set.Ioc 0 T, (∫⁻ x, ‖f (s, x)‖ₑ) ^ 2 * energy s)) := by
  obtain ⟨G, _, hmode, hforce⟩ := euclidean_duhamel_majorants hfreq hr σ f hf h₂ hD
  apply weighted_heat_convolution_energy volume ha hT m ‖σ‖ₑ (fun z => ‖f z‖ₑ) hf.enorm
  filter_upwards [hmode T ⟨hT, le_rfl⟩] with x hx
  let w := ENNReal.ofReal ((1 + ‖x‖) ^ m)
  let k (s : ℝ) := ENNReal.ofReal (Real.exp (a * ‖x‖ ^ 2 * (s - T)))
  have hheat : ENNReal.ofReal (Real.exp (-(a * ‖x‖ ^ 2 * T))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg ha.le (sq_nonneg _)) hT)))
  have hinit := mul_le_mul hheat (le_refl ‖f (0, x)‖ₑ) zero_le zero_le
  rw [one_mul] at hinit
  have h := mul_le_mul (le_refl w) (hx.trans (add_le_add_left hinit _)) zero_le zero_le
  rw [mul_add] at h
  refine h.trans (add_le_add_right ((lintegral_const_mul_le w _).trans ?_) _)
  apply lintegral_mono
  intro s
  dsimp only
  rw [ENNReal.ofReal_mul (norm_nonneg x), ofReal_norm]
  calc
    w * (k s * G (s, x)) ≤ w * (k s * ((‖σ‖ₑ * ∫⁻ y, ‖f (s, y)‖ₑ * ‖f (s, x - y)‖ₑ) * ‖x‖ₑ)) := by
      gcongr
      exact hforce s x
    _ = _ := by change _ = (‖x‖ₑ * k s) * (‖σ‖ₑ * (w * _)); ac_rfl

/-- The constructed local weighted solution satisfies the inverse-norm energy inequality at every time. -/
theorem exists_euclidean_mild_energy_pair {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hr : ∀ x, ‖frequency x‖ = ‖x‖) {m : ℕ} {a T : ℝ} (ha : 0 < a)
    (hT : 0 ≤ T) (σ : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (initial : Lp E 2 (volume : Measure V))
    (U : C(Set.Icc (0 : ℝ) T, Lp E 2 (volume : Measure V)))
    (K : ℝ → Lp E 2 (volume : Measure V) →L[ℝ] Lp E 2 (volume : Measure V) →L[ℝ]
      Lp E 2 (volume : Measure V))
    (hK : ContinuousOn K (Set.Ioi 0))
    (hKn : ∀ s > 0, ∀ Y Z, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹)
    (hKrep : ∀ t > 0, ∀ Y Z, (K t Y Z : V → E) =ᵐ[volume] fun x =>
      Real.exp (-(a * t * ‖x‖ ^ 2)) • (σ • euclideanLeray (frequency x)
        (((1 + ‖x‖) ^ m : ℝ) • euclideanFourierDivergence volume frequency
          (fun y => (((1 + ‖y‖) ^ m : ℝ))⁻¹ • Y y)
          (fun y => (((1 + ‖y‖) ^ m : ℝ))⁻¹ • Z y) x)))
    (hU : ∀ t : Set.Icc (0 : ℝ) T, U t = heatL2 (a * t) initial +
      ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT U s) (Set.IccExtend hT U s)) :
    let w (x : V) := (1 + ‖x‖) ^ m
    ∃ f : ℝ × V → E, Measurable f ∧
      (∀ s : ℝ, (fun x => (w x)⁻¹ • Set.IccExtend hT U s x) =ᵐ[volume] fun x => f (s, x)) ∧
      (∀ᵐ x ∂(volume : Measure V), f (0, x) = (w x)⁻¹ • initial x) ∧
      ∀ t ∈ Set.Icc 0 T,
        let energy (s : ℝ) := ∫⁻ x, (ENNReal.ofReal (w x) * ‖f (s, x)‖ₑ) ^ 2
        ((∫⁻ x, ‖f (t, x)‖ₑ / ‖x‖ₑ) +
          ENNReal.ofReal a * (∫⁻ s in Set.Ioc 0 t, ∫⁻ x, ‖x‖ₑ * ‖f (s, x)‖ₑ) ≤
        (∫⁻ x, ‖f (0, x)‖ₑ / ‖x‖ₑ) +
          ‖σ‖ₑ * (∫⁻ s in Set.Ioc 0 t, (∫⁻ x, ‖f (s, x)‖ₑ) ^ 2)) ∧
        energy t ≤ 4 * (energy 0 + ENNReal.ofReal ((2 * a)⁻¹) *
          ((‖σ‖ₑ * (ENNReal.ofReal ((2 : ℝ) ^ m) * 2)) ^ 2 *
            ∫⁻ s in Set.Ioc 0 t, (∫⁻ x, ‖f (s, x)‖ₑ) ^ 2 * energy s)) := by
  dsimp only
  obtain ⟨f, hf, hrep, hD⟩ :=
    exists_euclidean_mild_frequency_rep hfreq ha hT σ hC initial U K hK hKn hKrep hU
  have hzero := hD ⟨0, le_rfl, hT⟩
  have hinit : ∀ᵐ x ∂(volume : Measure V), f (0, x) = (((1 + ‖x‖) ^ m : ℝ))⁻¹ • initial x := by
    simpa using hzero
  refine ⟨f, hf, hrep, hinit, ?_⟩
  have h₂ (t : ℝ) : MemLp (fun x => f (t, x)) 2 (volume : Measure V) := by
    apply (Lp.memLp (Set.IccExtend hT U t)).of_le (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    filter_upwards [hrep t] with x hx
    change ‖f (t, x)‖ ≤ ‖Set.IccExtend hT U t x‖
    rw [← hx, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))))
  intro t ht
  have heq : ∀ t' ∈ Set.Icc 0 t, ∀ᵐ x ∂(volume : Measure V),
      f (t', x) = Real.exp (-(a * ‖x‖ ^ 2 * t')) • f (0, x) +
        ∫ s in 0..t', Real.exp (a * ‖x‖ ^ 2 * (s - t')) •
          (σ • euclideanLeray (frequency x) (euclideanFourierDivergence volume frequency
            (fun y => f (s, y)) (fun y => f (s, y)) x)) := by
    intro s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hidentity := hD ⟨s, hsT⟩
    filter_upwards [hidentity, hinit] with x hx hx₀
    change f (s, x) = _ at hx
    rw [← hx₀] at hx
    have hheat : -(a * s * ‖x‖ ^ 2) = -(a * ‖x‖ ^ 2 * s) := by ring
    have hkernel (r : ℝ) : -(a * (s - r) * ‖x‖ ^ 2) = a * ‖x‖ ^ 2 * (r - s) := by ring
    simpa only [hheat, hkernel] using hx
  exact ⟨euclidean_inverseNorm_energy hfreq hr ha.le ht.1 σ f hf h₂ heq,
    euclidean_weighted_energy hfreq hr ha ht.1 σ m f hf h₂ heq⟩

theorem exists_euclidean_mild_energy_rep {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hr : ∀ x, ‖frequency x‖ = ‖x‖) {m : ℕ} {a T : ℝ} (ha : 0 < a)
    (hT : 0 ≤ T) (σ : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (initial : Lp E 2 (volume : Measure V))
    (U : C(Set.Icc (0 : ℝ) T, Lp E 2 (volume : Measure V)))
    (K : ℝ → Lp E 2 (volume : Measure V) →L[ℝ] Lp E 2 (volume : Measure V) →L[ℝ]
      Lp E 2 (volume : Measure V))
    (hK : ContinuousOn K (Set.Ioi 0))
    (hKn : ∀ s > 0, ∀ Y Z, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹)
    (hKrep : ∀ t > 0, ∀ Y Z, (K t Y Z : V → E) =ᵐ[volume] fun x =>
      Real.exp (-(a * t * ‖x‖ ^ 2)) • (σ • euclideanLeray (frequency x)
        (((1 + ‖x‖) ^ m : ℝ) • euclideanFourierDivergence volume frequency
          (fun y => (((1 + ‖y‖) ^ m : ℝ))⁻¹ • Y y)
          (fun y => (((1 + ‖y‖) ^ m : ℝ))⁻¹ • Z y) x)))
    (hU : ∀ t : Set.Icc (0 : ℝ) T, U t = heatL2 (a * t) initial +
      ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT U s) (Set.IccExtend hT U s)) :
    let w (x : V) := (1 + ‖x‖) ^ m
    ∃ f : ℝ × V → E, Measurable f ∧
      (∀ s : ℝ, (fun x => (w x)⁻¹ • Set.IccExtend hT U s x) =ᵐ[volume] fun x => f (s, x)) ∧
      (∀ᵐ x ∂(volume : Measure V), f (0, x) = (w x)⁻¹ • initial x) ∧
      ∀ t ∈ Set.Icc 0 T,
        (∫⁻ x, ‖f (t, x)‖ₑ / ‖x‖ₑ) +
          ENNReal.ofReal a * (∫⁻ s in Set.Ioc 0 t, ∫⁻ x, ‖x‖ₑ * ‖f (s, x)‖ₑ) ≤
        (∫⁻ x, ‖f (0, x)‖ₑ / ‖x‖ₑ) +
          ‖σ‖ₑ * (∫⁻ s in Set.Ioc 0 t, (∫⁻ x, ‖f (s, x)‖ₑ) ^ 2) := by

  obtain ⟨f, hf, hrep, hinit, he⟩ := exists_euclidean_mild_energy_pair hfreq hr ha hT σ hC
    initial U K hK hKn hKrep hU
  exact ⟨f, hf, hrep, hinit, fun t ht => (he t ht).1⟩

/-- Multiplication by a square-integrable scalar multiplier is Lipschitz
from Fourier L² into Fourier L¹. -/
theorem exists_lipschitz_L2_to_L1_multiplier {V E : Type*} [MeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure V}
    {b : V → ℝ} (hb : MemLp b 2 μ) :
    ∃ B : Lp E 2 μ → Lp E 1 μ,
      LipschitzWith (eLpNorm b 2 μ).toNNReal B ∧
      ∀ U, (B U : V → E) =ᵐ[μ] fun x => b x • U x := by
  letI : ENNReal.HolderTriple 2 2 1 := by
    have h : Real.HolderTriple 2 2 1 := by constructor <;> norm_num
    simpa using h.ennrealOfReal
  have bound (U : Lp E 2 μ) : eLpNorm (fun x => b x • U x) 1 μ ≤ eLpNorm b 2 μ * ‖U‖ₑ := by
    rw [Lp.enorm_def]
    exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      (Lp.memLp U).aestronglyMeasurable hb.aestronglyMeasurable
  have mem (U : Lp E 2 μ) : MemLp (fun x => b x • U x) 1 μ :=
    ⟨hb.aestronglyMeasurable.smul (Lp.memLp U).aestronglyMeasurable,
      (bound U).trans_lt (ENNReal.mul_lt_top hb.2 enorm_lt_top)⟩
  let B (U : Lp E 2 μ) := (mem U).toLp (fun x => b x • U x)
  have hrep (U : Lp E 2 μ) : (B U : V → E) =ᵐ[μ] fun x => b x • U x :=
    (mem U).coeFn_toLp
  refine ⟨B, fun U W => ?_, hrep⟩
  rw [edist_eq_enorm_sub, edist_eq_enorm_sub, Lp.enorm_def,
    ENNReal.coe_toNNReal hb.2.ne]
  calc
    _ = eLpNorm (fun x => b x • (U - W) x) 1 μ := by
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (B U) (B W), hrep U, hrep W, Lp.coeFn_sub U W]
        with x h₁ h₂ h₃ h₄
      simp only [Pi.sub_apply] at h₁ h₄
      rw [h₁, h₂, h₃, h₄, smul_sub]
    _ ≤ _ := bound (U - W)

private theorem euclidean_mass_multipliers {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) :
    let b (x : V) := (((1 + ‖x‖) ^ (m + 1) : ℝ))⁻¹
    MemLp b 2 volume ∧ MemLp (fun x => ‖x‖ * b x) 2 volume := by
  let b (x : V) := (((1 + ‖x‖) ^ (m + 1) : ℝ))⁻¹
  have hb : MemLp b 2 volume := memLp_polynomialWeight_inv (by omega)
  have hc : MemLp (fun x : V => ‖x‖ * b x) 2 volume := by
    apply (memLp_polynomialWeight_inv (V := V) hm).of_le (by dsimp [b]; fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (by dsimp [b]; positivity), Real.norm_of_nonneg (by positivity)]
    dsimp [b]
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm ‖x‖]
    calc
      _ = ((1 + ‖x‖) ^ m)⁻¹ * (‖x‖ * (1 + ‖x‖)⁻¹) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by
        rw [← div_eq_mul_inv]
        exact (div_le_one (by positivity)).2 (by linarith))
  exact ⟨hb, hc⟩

/-- Above one derivative beyond half the dimension, both Fourier masses
in the continuation estimate vary continuously with the weighted state. -/
theorem continuous_euclidean_fourier_masses {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) :
    Continuous (fun U : Lp E 2 (volume : Measure V) =>
      ∫ x, ‖(((1 + ‖x‖) ^ (m + 1) : ℝ))⁻¹ • U x‖) ∧
    Continuous (fun U : Lp E 2 (volume : Measure V) =>
      ∫ x, ‖x‖ * ‖(((1 + ‖x‖) ^ (m + 1) : ℝ))⁻¹ • U x‖) := by
  let b (x : V) := (((1 + ‖x‖) ^ (m + 1) : ℝ))⁻¹
  obtain ⟨hb, hc⟩ := euclidean_mass_multipliers hm
  have mass {q : V → ℝ} (hq : MemLp q 2 (volume : Measure V)) :
      Continuous (fun U : Lp E 2 (volume : Measure V) => ∫ x, ‖q x • U x‖) := by
    obtain ⟨B, hB, hrep⟩ := exists_lipschitz_L2_to_L1_multiplier (E := E) hq
    have heq (U : Lp E 2 (volume : Measure V)) : ‖B U‖ = ∫ x, ‖q x • U x‖ := by
      have hmU : AEStronglyMeasurable (fun x => ‖q x • U x‖) volume :=
        (hq.aestronglyMeasurable.smul (Lp.memLp U).aestronglyMeasurable).norm
      rw [Lp.norm_def, eLpNorm_congr_ae (hrep U), eLpNorm_one_eq_lintegral_enorm,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _) hmU]
      simp only [← ofReal_norm]
    simpa only [heq] using hB.continuous.norm
  refine ⟨mass hb, ?_⟩
  simpa only [mul_smul, norm_smul (‖_‖ : ℝ), Real.norm_of_nonneg (norm_nonneg _)] using mass hc

/-- Interpolation for a measurable Euclidean Fourier slice, using the
extended inverse mass from the mild energy inequality. -/
theorem euclidean_inverseMass_interpolation {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {f : V → E} (hf : Measurable f)
    (hlo : (∫⁻ x, ‖f x‖ₑ / ‖x‖ₑ) ≠ ⊤)
    (hhi : Integrable (fun x => ‖x‖ * ‖f x‖) volume) :
    (∫ x, ‖f x‖) ^ 2 ≤ (∫⁻ x, ‖f x‖ₑ / ‖x‖ₑ).toReal * (∫ x, ‖x‖ * ‖f x‖) := by
  have hr : ∀ᵐ x ∂(volume : Measure V), 0 < ‖x‖ := by
    have hn : ∀ᵐ x ∂(volume : Measure V), x ≠ 0 := by
      rw [ae_iff]
      simpa using (measure_singleton (μ := (volume : Measure V)) (0 : V))
    filter_upwards [hn] with x hx
    exact norm_pos_iff.mpr hx
  have heq : (∫⁻ x, ENNReal.ofReal (‖f x‖ / ‖x‖)) = ∫⁻ x, ‖f x‖ₑ / ‖x‖ₑ := by
    apply lintegral_congr_ae
    filter_upwards [hr] with x hx
    rw [ENNReal.ofReal_div_of_pos hx, ofReal_norm, ofReal_norm]
  have hm := hf.norm.div measurable_norm
  have hi : Integrable (fun x => ‖f x‖ / ‖x‖) volume := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖‖f x‖ / ‖x‖‖ₑ) < ⊤
    simp_rw [Real.enorm_eq_ofReal (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact heq ▸ hlo.lt_top
  have hid : (∫ x, ‖f x‖ / ‖x‖) = (∫⁻ x, ‖f x‖ₑ / ‖x‖ₑ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
      div_nonneg (norm_nonneg (f x)) (norm_nonneg x)) hm.aestronglyMeasurable, heq]
  have hhigh : Integrable (fun x => ‖f x‖ * ‖x‖) volume := by simpa only [mul_comm] using hhi
  have h := inverseNorm_interpolation_ae volume (fun x => norm_nonneg (f x)) norm_nonneg hr
    (Real.continuous_sqrt.measurable.comp hm).aestronglyMeasurable
    (Real.continuous_sqrt.measurable.comp (hf.norm.mul measurable_norm)).aestronglyMeasurable hi hhigh
  rw [hid] at h
  have hs : (fun x => ‖f x‖ * ‖x‖) = fun x => ‖x‖ * ‖f x‖ := funext fun _ => mul_comm _ _
  rwa [hs] at h

/-- Small initial inverse mass bounds the accumulated dissipation and
squared Fourier mass of a Euclidean path satisfying the mild energy estimate. -/
theorem euclidean_fourier_mass_budget {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (σ : ℂ)
    (f : ℝ × V → E) (hf : Measurable f) :
    let A (t : ℝ) := ∫⁻ x, ‖f (t, x)‖ₑ / ‖x‖ₑ
    let B (t : ℝ) := ∫ x, ‖f (t, x)‖
    let D (t : ℝ) := ∫ x, ‖x‖ * ‖f (t, x)‖
    A 0 ≠ ⊤ → ‖σ‖ * (A 0).toReal < a →
    ContinuousOn B (Set.Icc 0 T) → ContinuousOn D (Set.Icc 0 T) →
    (∀ t, Integrable (fun x => ‖f (t, x)‖) volume) →
    (∀ t, Integrable (fun x => ‖x‖ * ‖f (t, x)‖) volume) →
    (∀ t ∈ Set.Icc 0 T, A t +
      ENNReal.ofReal a * (∫⁻ s in Set.Ioc 0 t, ∫⁻ x, ‖x‖ₑ * ‖f (s, x)‖ₑ) ≤ A 0 +
      ‖σ‖ₑ * (∫⁻ s in Set.Ioc 0 t, (∫⁻ x, ‖f (s, x)‖ₑ) ^ 2)) →
    ∀ t ∈ Set.Icc 0 T, A t ≠ ⊤ ∧
      (A t).toReal + (a - ‖σ‖ * (A 0).toReal) * (∫ s in 0..t, D s) ≤ (A 0).toReal ∧
      (∫ s in 0..t, B s ^ 2) ≤ (A 0).toReal ^ 2 / (a - ‖σ‖ * (A 0).toReal) := by
  intro A B D hinit hsmall hB hD hiB hiD henergy
  have hBnorm (s : ℝ) : ENNReal.ofReal (B s) = ∫⁻ x, ‖f (s, x)‖ₑ := by
    unfold B
    rw [ofReal_integral_eq_lintegral_ofReal (hiB s) (Eventually.of_forall fun _ => norm_nonneg _)]
    simp only [ofReal_norm]
  have hDnorm (s : ℝ) : ENNReal.ofReal (D s) = ∫⁻ x, ‖x‖ₑ * ‖f (s, x)‖ₑ := by
    unfold D
    rw [ofReal_integral_eq_lintegral_ofReal (hiD s)
      (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  apply inverseNorm_budget_of_lintegral_energy hT ha (norm_nonneg σ) hinit hsmall hB hD
    (fun s _ => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro s _ hs
    exact euclidean_inverseMass_interpolation
      (hf := (show Measurable (fun x => f (s, x)) from hf.comp (measurable_const.prodMk measurable_id)))
      hs (hiD s)
  · intro t ht
    simpa only [hBnorm, hDnorm, ofReal_norm] using henergy t ht
  · exact fun s _ => integral_nonneg fun _ => norm_nonneg _

/-- The weighted frequency energy in the Duhamel inequality is the squared
norm of the state used by the local existence theorem. -/
theorem weighted_energy_eq_state_norm {V E : Type*} [MeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure V}
    (U : Lp E 2 μ) {w : V → ℝ} (hw : ∀ x, 0 < w x) {f : V → E}
    (hrep : (fun x => (w x)⁻¹ • U x) =ᵐ[μ] f) :
    (∫⁻ x, (ENNReal.ofReal (w x) * ‖f x‖ₑ) ^ 2 ∂μ) = ENNReal.ofReal (‖U‖ ^ 2) := by
  have he : (∫⁻ x, (ENNReal.ofReal (w x) * ‖f x‖ₑ) ^ 2 ∂μ) = ∫⁻ x, ‖U x‖ₑ ^ 2 ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hrep] with x hx
    change (ENNReal.ofReal (w x) * ‖f x‖ₑ) ^ 2 = ‖U x‖ₑ ^ 2
    rw [← hx, ← ofReal_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hw x).le),
      ← ENNReal.ofReal_mul (hw x).le, ← mul_assoc, mul_inv_cancel₀ (hw x).ne', one_mul, ofReal_norm]
  rw [he, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The local mild path obeys the small-data bounds with the inverse mass of its initial data. -/
theorem exists_euclidean_mild_restart_bound {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hr : ∀ x, ‖frequency x‖ = ‖x‖) {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {a T : ℝ} (ha : 0 < a)
    (hT : 0 ≤ T) (σ : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (initial : Lp E 2 (volume : Measure V))
    (U : C(Set.Icc (0 : ℝ) T, Lp E 2 (volume : Measure V)))
    (K : ℝ → Lp E 2 (volume : Measure V) →L[ℝ] Lp E 2 (volume : Measure V) →L[ℝ]
      Lp E 2 (volume : Measure V))
    (hK : ContinuousOn K (Set.Ioi 0))
    (hKn : ∀ s > 0, ∀ Y Z, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹)
    (hKrep : ∀ t > 0, ∀ Y Z, (K t Y Z : V → E) =ᵐ[volume] fun x =>
      Real.exp (-(a * t * ‖x‖ ^ 2)) • (σ • euclideanLeray (frequency x)
        (((1 + ‖x‖) ^ (m + 1) : ℝ) • euclideanFourierDivergence volume frequency
          (fun y => (((1 + ‖y‖) ^ (m + 1) : ℝ))⁻¹ • Y y)
          (fun y => (((1 + ‖y‖) ^ (m + 1) : ℝ))⁻¹ • Z y) x)))
    (hU : ∀ t : Set.Icc (0 : ℝ) T, U t = heatL2 (a * t) initial +
      ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT U s) (Set.IccExtend hT U s)) :
    let w (x : V) := (1 + ‖x‖) ^ (m + 1)
    let A₀ := ∫⁻ x, ‖(w x)⁻¹ • initial x‖ₑ / ‖x‖ₑ
    A₀ ≠ ⊤ → ‖σ‖ * A₀.toReal < a →
    ∃ f : ℝ × V → E, Measurable f ∧
      (∀ s : ℝ, (fun x => (w x)⁻¹ • Set.IccExtend hT U s x) =ᵐ[volume] fun x => f (s, x)) ∧
      ∀ t ∈ Set.Icc 0 T,
        let A := ∫⁻ x, ‖f (t, x)‖ₑ / ‖x‖ₑ
        A ≠ ⊤ ∧ A.toReal + (a - ‖σ‖ * A₀.toReal) *
          (∫ s in 0..t, ∫ x, ‖x‖ * ‖f (s, x)‖) ≤ A₀.toReal ∧
          (∫ s in 0..t, (∫ x, ‖f (s, x)‖) ^ 2) ≤ A₀.toReal ^ 2 / (a - ‖σ‖ * A₀.toReal) ∧
          ‖Set.IccExtend hT U t‖ ^ 2 ≤ 4 * ‖initial‖ ^ 2 * Real.exp
            ((4 * (2 * a)⁻¹ * (‖σ‖ * (2 ^ (m + 1) * 2)) ^ 2) *
              (A₀.toReal ^ 2 / (a - ‖σ‖ * A₀.toReal))) := by
  intro w A₀ hfin hsmall
  obtain ⟨f, hf, hrep, hzero, he⟩ := exists_euclidean_mild_energy_pair
    hfreq hr ha hT σ hC initial U K hK hKn hKrep hU
  have h₀ : (∫⁻ x, ‖f (0, x)‖ₑ / ‖x‖ₑ) = A₀ := by
    apply lintegral_congr_ae
    filter_upwards [hzero] with x hx
    rw [hx]
  let u := Set.IccExtend hT U
  have hu : Continuous u := continuous_IccExtend_iff.mpr U.continuous
  let b (x : V) := (w x)⁻¹
  have hmass (s : ℝ) : (fun x => ‖b x • u s x‖) =ᵐ[volume] fun x => ‖f (s, x)‖ :=
    (hrep s).fun_comp norm
  have hdiss (s : ℝ) : (fun x => ‖x‖ * ‖b x • u s x‖) =ᵐ[volume] fun x => ‖x‖ * ‖f (s, x)‖ :=
    Filter.EventuallyEq.mul (Filter.EventuallyEq.rfl) (hmass s)
  obtain ⟨cb, cd⟩ := continuous_euclidean_fourier_masses (E := E) hm
  obtain ⟨hb, hc⟩ := euclidean_mass_multipliers hm
  have hb₀ (x : V) : 0 ≤ b x := by dsimp [b, w]; positivity
  have hbi (s : ℝ) : Integrable (fun x => ‖f (s, x)‖) volume := by
    have h := hb.integrable_mul (Lp.memLp (u s)).norm
    change Integrable (fun x => b x * ‖u s x‖) volume at h
    apply Integrable.congr _ (hmass s)
    simpa only [norm_smul, Real.norm_of_nonneg (hb₀ _)] using h
  have hdi (s : ℝ) : Integrable (fun x => ‖x‖ * ‖f (s, x)‖) volume := by
    have h := hc.integrable_mul (Lp.memLp (u s)).norm
    change Integrable (fun x => (‖x‖ * b x) * ‖u s x‖) volume at h
    apply Integrable.congr _ (hdiss s)
    simpa only [norm_smul, Real.norm_of_nonneg (hb₀ _), mul_assoc] using h
  have cb' : Continuous (fun s => ∫ x, ‖f (s, x)‖) :=
    (cb.comp hu).congr (fun s => integral_congr_ae (hmass s))
  have cd' : Continuous (fun s => ∫ x, ‖x‖ * ‖f (s, x)‖) :=
    (cd.comp hu).congr (fun s => integral_congr_ae (hdiss s))
  have budget := euclidean_fourier_mass_budget hT ha.le σ f hf
    (h₀.trans_ne hfin) (by simpa only [h₀] using hsmall) cb'.continuousOn cd'.continuousOn hbi hdi (fun t ht => (he t ht).1)

  let B (s : ℝ) := ∫ x, ‖f (s, x)‖
  let energy (s : ℝ) := ‖u s‖ ^ 2
  let L : ℝ := 4 * (2 * a)⁻¹ * (‖σ‖ * (2 ^ (m + 1) * 2)) ^ 2
  have hw (x : V) : 0 < w x := by dsimp [w]; positivity
  have hEn (s : ℝ) : (∫⁻ x, (ENNReal.ofReal ((1 + ‖x‖) ^ (m+1)) * ‖f (s,x)‖ₑ) ^ 2) =
      ENNReal.ofReal (energy s) := weighted_energy_eq_state_norm (u s) hw (hrep s)
  have hrep₀ : (fun x => (w x)⁻¹ • initial x) =ᵐ[volume] fun x => f (0, x) :=
    hzero.mono fun _ hx => hx.symm
  have hEn₀ := weighted_energy_eq_state_norm initial hw hrep₀
  have hBn (s : ℝ) : (∫⁻ x, ‖f (s, x)‖ₑ) = ENNReal.ofReal (B s) := by
    unfold B
    rw [ofReal_integral_eq_lintegral_ofReal (hbi s) (Eventually.of_forall fun _ => norm_nonneg _)]
    simp only [ofReal_norm]
  have hB₀ (s : ℝ) : 0 ≤ B s := integral_nonneg fun _ => norm_nonneg _
  have hcont : Continuous (fun s => B s ^ 2 * energy s) := (cb'.pow 2).mul (hu.norm.pow 2)
  have hineq (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      energy t ≤ 4 * ‖initial‖ ^ 2 + L * (∫ s in 0..t, B s ^ 2 * energy s) := by
    have h := (he t ht).2
    change (∫⁻ x, (ENNReal.ofReal (w x) * ‖f (t, x)‖ₑ) ^ 2) ≤ _ at h
    dsimp only at h
    rw [hEn₀, weighted_energy_eq_state_norm (u t) hw (hrep t)] at h
    simp only [hEn, hBn, ← ENNReal.ofReal_pow (hB₀ _), ← ENNReal.ofReal_mul (sq_nonneg _)] at h
    have hi : (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (B s ^ 2 * energy s)) =
        ENNReal.ofReal (∫ s in 0..t, B s ^ 2 * energy s) := by
      rw [intervalIntegral.integral_of_le ht.1]
      exact (ofReal_integral_eq_lintegral_ofReal ((hcont.intervalIntegrable 0 t).1)
        (Eventually.of_forall fun s => mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
    rw [hi] at h
    have hI₀ : 0 ≤ ∫ s in 0..t, B s ^ 2 * energy s :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hcoeff : 0 ≤ (2 * a)⁻¹ := by positivity
    have hgoal : ENNReal.ofReal (energy t) ≤ ENNReal.ofReal
        (4 * (‖initial‖ ^ 2 + (2 * a)⁻¹ *
          ((‖σ‖ * (2 ^ (m + 1) * 2)) ^ 2 * ∫ s in 0..t, B s ^ 2 * energy s))) := by
      simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (4 : ℝ)),
        ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hcoeff (mul_nonneg (sq_nonneg _) hI₀)),
        ENNReal.ofReal_mul hcoeff, ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow (by positivity : 0 ≤ ‖σ‖ * ((2 : ℝ) ^ (m+1) * 2)),
        ENNReal.ofReal_mul (norm_nonneg σ), ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (m+1)),
        ENNReal.ofReal_ofNat, ofReal_norm] using h
    have hrhs : 0 ≤ 4 * (‖initial‖ ^ 2 + (2 * a)⁻¹ *
        ((‖σ‖ * (2 ^ (m + 1) * 2)) ^ 2 * ∫ s in 0..t, B s ^ 2 * energy s)) := by positivity
    exact ((ENNReal.ofReal_le_ofReal_iff hrhs).mp hgoal).trans_eq (by unfold L; ring)
  refine ⟨f, hf, hrep, ?_⟩
  intro t ht
  have hb := budget t ht
  simp only [h₀] at hb
  refine ⟨hb.1, hb.2.1, hb.2.2, ?_⟩
  exact weighted_energy_le_exp_budget (T := t) (E := energy) (B := B) (M := 4 * ‖initial‖ ^ 2) ht.1 (by positivity) (show 0 ≤ L by dsimp [L]; positivity)
    (hu.norm.pow 2).continuousOn cb'.continuousOn
    (fun s hs => hineq s ⟨hs.1, hs.2.trans ht.2⟩) hb.2.2

/-- The local mild path obeys the small-data bounds with the inverse mass of its initial data. -/
theorem exists_euclidean_mild_budget_rep {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hr : ∀ x, ‖frequency x‖ = ‖x‖) {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {a T : ℝ} (ha : 0 < a)
    (hT : 0 ≤ T) (σ : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (initial : Lp E 2 (volume : Measure V))
    (U : C(Set.Icc (0 : ℝ) T, Lp E 2 (volume : Measure V)))
    (K : ℝ → Lp E 2 (volume : Measure V) →L[ℝ] Lp E 2 (volume : Measure V) →L[ℝ]
      Lp E 2 (volume : Measure V))
    (hK : ContinuousOn K (Set.Ioi 0))
    (hKn : ∀ s > 0, ∀ Y Z, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹)
    (hKrep : ∀ t > 0, ∀ Y Z, (K t Y Z : V → E) =ᵐ[volume] fun x =>
      Real.exp (-(a * t * ‖x‖ ^ 2)) • (σ • euclideanLeray (frequency x)
        (((1 + ‖x‖) ^ (m + 1) : ℝ) • euclideanFourierDivergence volume frequency
          (fun y => (((1 + ‖y‖) ^ (m + 1) : ℝ))⁻¹ • Y y)
          (fun y => (((1 + ‖y‖) ^ (m + 1) : ℝ))⁻¹ • Z y) x)))
    (hU : ∀ t : Set.Icc (0 : ℝ) T, U t = heatL2 (a * t) initial +
      ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT U s) (Set.IccExtend hT U s)) :
    let w (x : V) := (1 + ‖x‖) ^ (m + 1)
    let A₀ := ∫⁻ x, ‖(w x)⁻¹ • initial x‖ₑ / ‖x‖ₑ
    A₀ ≠ ⊤ → ‖σ‖ * A₀.toReal < a →
    ∃ f : ℝ × V → E, Measurable f ∧
      (∀ s : ℝ, (fun x => (w x)⁻¹ • Set.IccExtend hT U s x) =ᵐ[volume] fun x => f (s, x)) ∧
      ∀ t ∈ Set.Icc 0 T,
        let A := ∫⁻ x, ‖f (t, x)‖ₑ / ‖x‖ₑ
        A ≠ ⊤ ∧ A.toReal + (a - ‖σ‖ * A₀.toReal) *
          (∫ s in 0..t, ∫ x, ‖x‖ * ‖f (s, x)‖) ≤ A₀.toReal ∧
          (∫ s in 0..t, (∫ x, ‖f (s, x)‖) ^ 2) ≤ A₀.toReal ^ 2 / (a - ‖σ‖ * A₀.toReal) := by
  intro w A₀ hfin hsmall
  obtain ⟨f, hf, hrep, hb⟩ := exists_euclidean_mild_restart_bound hfreq hr hm ha hT σ hC
    initial U K hK hKn hKrep hU hfin hsmall
  exact ⟨f, hf, hrep, fun t ht => ⟨(hb t ht).1, (hb t ht).2.1, (hb t ht).2.2.1⟩⟩

section WeightedPath

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]

/-- Every global weighted mild path obeys a single squared norm bound on the
whole time half-line under the inverse-frequency smallness condition. -/
theorem global_mild_weighted_norm_bound {frequency : V → E} (hfreq : Measurable frequency)
    (hr : ∀ x, ‖frequency x‖ = ‖x‖) {m : ℕ} (hm : Module.finrank ℝ V < 2 * m)
    {a : ℝ} (ha : 0 < a) (σ : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (initial : Lp E 2 (volume : Measure V)) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1 + ‖x‖) ^ (m + 1)
    let unweight (Y : H) (x : V) := (w x)⁻¹ • Y x
    let A₀ := ∫⁻ x, ‖unweight initial x‖ₑ / ‖x‖ₑ
    ∀ (K : ℝ → H →L[ℝ] H →L[ℝ] H), ContinuousOn K (Set.Ioi 0) →
      (∀ s > 0, ∀ Y Z : H, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹) →
      (∀ t > 0, ∀ Y Z : H, (K t Y Z : V → E) =ᵐ[volume] fun x =>
        σ • (Real.exp (-(a * t * ‖x‖ ^ 2)) • euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (unweight Y) (unweight Z) x))) →
      ∀ z : ℝ → H, Continuous z →
        (∀ t ≥ 0, z t = heatL2 (a*t) initial + ∫ s in 0..t, K (t-s) (z s) (z s)) →
        A₀ ≠ ⊤ → ‖σ‖ * A₀.toReal < a →
        ∀ t ≥ 0, ‖z t‖ ^ 2 ≤ 4 * ‖initial‖ ^ 2 * Real.exp
          ((4 * (2 * a)⁻¹ * (‖σ‖ * (2 ^ (m + 1) * 2)) ^ 2) *
            (A₀.toReal ^ 2 / (a - ‖σ‖ * A₀.toReal))) := by
  intro H w unweight A₀ K hc hKn hKr z hz he hfin hsmall T hT
  let U : C(Set.Icc (0 : ℝ) T,H) := ⟨fun s => z s, hz.comp continuous_subtype_val⟩
  have hag (s : ℝ) (hs : s ∈ Set.Icc 0 T) : Set.IccExtend hT U s = z s :=
    Set.IccExtend_of_mem hT U hs
  have hU (t : Set.Icc (0 : ℝ) T) : U t = heatL2 (a*t) initial +
      ∫ s in 0..(t : ℝ), K ((t : ℝ)-s) (Set.IccExtend hT U s) (Set.IccExtend hT U s) := by
    change z t = _
    rw [he t t.property.1]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le t.property.1] at hs
    simp only [hag s ⟨hs.1, hs.2.trans t.property.2⟩]
  have hrep (t : ℝ) (ht : 0 < t) (Y Z : H) := (hKr t ht Y Z).trans
    (Eventually.of_forall fun x => smul_comm _ _ _)
  obtain ⟨_,_,_,hb⟩ := exists_euclidean_mild_restart_bound hfreq hr hm ha hT σ hC
    initial U K hc hKn hrep hU hfin hsmall
  have hs : T ∈ Set.Icc 0 T := ⟨hT,le_rfl⟩
  simpa only [hag T hs] using (hb T hs).2.2.2

end WeightedPath

/-- One positive restart time works for the endpoint of every local solution from the original small datum. -/
theorem euclidean_mild_uniform_restart {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {ν : ℝ} (hν : 0 < ν) (initial : Lp E 2 (volume : Measure V)) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1 + ‖x‖) ^ (m + 1)
    let unweight (U : H) (x : V) := (w x)⁻¹ • U x
    let a := ν * (2 * Real.pi) ^ 2
    let σ : ℂ := -(2 * Real.pi) * Complex.I
    let A₀ := ∫⁻ x, ‖unweight initial x‖ₑ / ‖x‖ₑ
    A₀ ≠ ⊤ → ‖σ‖ * A₀.toReal < a →
    ∃ (K : ℝ → H →L[ℝ] H →L[ℝ] H) (C : ℝ), 0 ≤ C ∧ ContinuousOn K (Set.Ioi 0) ∧
      (∀ s > 0, ∀ Y Z : H, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹) ∧
      (∀ t > 0, ∀ Y Z : H, (K t Y Z : V → E) =ᵐ[volume] fun x =>
        σ • (Real.exp (-(a * t * ‖x‖ ^ 2)) • euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (unweight Y) (unweight Z) x))) ∧
      ∃ (δ : ℝ) (hδ : 0 < δ),
        let solves (T : ℝ) (hT : 0 ≤ T) (y : H) (U : C(Set.Icc (0 : ℝ) T, H)) :=
          ∀ t : Set.Icc (0 : ℝ) T, U t = heatL2 (a * t) y +
            ∫ s in 0..(t : ℝ), K ((t : ℝ) - s) (Set.IccExtend hT U s) (Set.IccExtend hT U s)
        (∃ U, solves δ hδ.le initial U) ∧
        ∀ T (hT : 0 ≤ T) U, solves T hT initial U →
          ∃ W, solves δ hδ.le (U ⟨T, hT, le_rfl⟩) W := by
  intro H w unweight a σ A₀ hfin hsmall
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨K, C, hC, hc, hKn, hKrep, hlocal⟩ :=
    exists_uniform_euclidean_mild_solution hfreq hnorm (m := m+1) (by omega) hν
  let L : ℝ := 4 * (2 * a)⁻¹ * (‖σ‖ * (2 ^ (m+1) * 2)) ^ 2
  let bound := 4 * ‖initial‖ ^ 2 * Real.exp (L * (A₀.toReal ^ 2 / (a - ‖σ‖ * A₀.toReal)))
  let M := max ‖initial‖ (Real.sqrt bound)
  obtain ⟨δ, hδ, hsolve⟩ := hlocal M ((norm_nonneg _).trans (le_max_left ..))
  refine ⟨K, C, hC, hc, hKn, hKrep, δ, hδ, ?_⟩
  intro solves
  have localPath (y : H) (hy : ‖y‖ ≤ M) : ∃ U, solves δ hδ.le y U := by
    obtain ⟨free, U, _, _, hstart, _, _, _, hrestart⟩ := hsolve y hy
    refine ⟨U, fun t => ?_⟩
    have h := hrestart ⟨0, le_rfl, hδ.le⟩ t t.property.1
    simpa only [sub_zero, hstart] using h
  refine ⟨localPath initial (le_max_left ..), ?_⟩
  intro T hT U hU
  have hrep (t : ℝ) (ht : 0 < t) (Y Z : H) := (hKrep t ht Y Z).trans
    (Filter.Eventually.of_forall fun x => smul_comm σ (Real.exp (-(a * t * ‖x‖ ^ 2))) _)
  obtain ⟨f, hf, hrepU, hb⟩ := exists_euclidean_mild_restart_bound hfreq hnorm hm ha hT σ hC
    initial U K hc hKn hrep hU hfin hsmall
  have hsq := (hb T ⟨hT, le_rfl⟩).2.2.2
  rw [Set.IccExtend_of_mem hT U (show T ∈ Set.Icc 0 T from ⟨hT, le_rfl⟩)] at hsq
  exact localPath _ ((Real.le_sqrt_of_sq_le hsq).trans (le_max_right ..))

/-- Global Euclidean weighted Fourier mild evolution for small inverse-frequency initial mass. -/
theorem exists_global_euclidean_mild_solution {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {ν : ℝ} (hν : 0 < ν) (initial : Lp E 2 (volume : Measure V)) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1 + ‖x‖) ^ (m + 1)
    let unweight (U : H) (x : V) := (w x)⁻¹ • U x
    let a := ν * (2 * Real.pi) ^ 2
    let σ : ℂ := -(2 * Real.pi) * Complex.I
    let A₀ := ∫⁻ x, ‖unweight initial x‖ₑ / ‖x‖ₑ
    A₀ ≠ ⊤ → ‖σ‖ * A₀.toReal < a →
    ∃ (K : ℝ → H →L[ℝ] H →L[ℝ] H) (C : ℝ), 0 ≤ C ∧ ContinuousOn K (Set.Ioi 0) ∧
      (∀ s > 0, ∀ Y Z : H, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹) ∧
      (∀ t > 0, ∀ Y Z : H, (K t Y Z : V → E) =ᵐ[volume] fun x =>
        σ • (Real.exp (-(a * t * ‖x‖ ^ 2)) • euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (unweight Y) (unweight Z) x))) ∧
      ∃ z : ℝ → H, Continuous z ∧ z 0 = initial ∧
        ∀ t ≥ 0, z t = heatL2 (a*t) initial + ∫ s in 0..t, K (t-s) (z s) (z s) := by
  intro H w unweight a σ A₀ hfin hsmall
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨K, C, hC, hc, hKn, hKrep, δ, hδ, hstart, hrestart⟩ :=
    euclidean_mild_uniform_restart hfreq hnorm hm hν initial hfin hsmall
  let S (d : ℝ) : H →L[ℝ] H := heatL2CLM (a*d)
  have hS (d : ℝ) (hd : 0 ≤ d) (b : ℝ) (hb : 0 ≤ b) (y : H) :
      S d (S b y) = S (d+b) y := by
    change heatL2 (a*d) (heatL2 (a*b) y) = heatL2 (a*(d+b)) y
    rw [mul_add, heatL2_add_time (mul_nonneg ha.le hd) (mul_nonneg ha.le hb)]
  have hK (d : ℝ) (hd : 0 ≤ d) (b : ℝ) (hb : 0 < b) (y : H) :
      S d (K b y y) = K (d+b) y y := by
    apply heatL2_comp_of_fourierSymbol ha.le (fun t => K t y y)
      (fun x => σ • euclideanLeray (frequency x)
        (w x • euclideanFourierDivergence volume frequency (unweight y) (unweight y) x)) _ hd hb
    intro t ht
    filter_upwards [hKrep t ht y y] with x hx
    exact hx.trans (smul_comm _ _ _)
  let eqn (t : ℝ) (y : H) (u : ℝ → H) := u t = S t y + ∫ s in 0..t, K (t-s) (u s) (u s)
  let P (T : ℝ) (u : ℝ → H) := ∀ t ∈ Set.Icc 0 T, eqn t initial u
  have transfer {t : ℝ} (ht : 0 ≤ t) (y : H) {u v : ℝ → H}
      (he : eqn t y u) (hag : ∀ s ∈ Set.Icc 0 t, u s = v s) : eqn t y v := by
    unfold eqn at *
    rw [← hag t ⟨ht, le_rfl⟩, he]
    congr 1
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht]
    intro s hs
    simp only [hag s hs]
  have atZero {T : ℝ} (hT : 0 ≤ T) (y : H) {u : ℝ → H}
      (h : ∀ t ∈ Set.Icc 0 T, eqn t y u) : u 0 = y := by
    have hz := h 0 ⟨le_rfl, hT⟩
    change u 0 = heatL2 (a * 0) y + ∫ s in (0 : ℝ)..0, K (0-s) (u s) (u s) at hz
    simpa [heatL2_zero] using hz
  obtain ⟨U, hU⟩ := hstart
  have first : ∃ u, Continuous u ∧ P δ u := by
    refine ⟨Set.IccExtend hδ.le U, continuous_IccExtend_iff.mpr U.continuous, ?_⟩
    intro t ht
    unfold eqn
    rw [Set.IccExtend_of_mem hδ.le U ht]
    exact hU ⟨t, ht⟩
  have step (T : ℝ) (hTδ : δ ≤ T) (u : ℝ → H) (hu : Continuous u) (hp : P T u) :
      ∃ z, Continuous z ∧ P (T+δ) z ∧ ∀ t ≤ T, z t = u t := by
    have hT := hδ.le.trans hTδ
    let V : C(Set.Icc (0 : ℝ) T, H) := ⟨fun s => u s, hu.comp continuous_subtype_val⟩
    have hag (s : ℝ) (hs : s ∈ Set.Icc 0 T) : Set.IccExtend hT V s = u s :=
      Set.IccExtend_of_mem hT V hs
    obtain ⟨W, hW⟩ := hrestart T hT V (by
      intro t
      have hh := transfer t.property.1 initial (hp t t.property)
        (v := Set.IccExtend hT V) (fun s hs => (hag s ⟨hs.1, hs.2.trans t.property.2⟩).symm)
      unfold eqn at hh
      rwa [hag t t.property] at hh)
    let v := Set.IccExtend hδ.le W
    have hv : Continuous v := continuous_IccExtend_iff.mpr W.continuous
    have hvEq (t : ℝ) (ht : t ∈ Set.Icc 0 δ) : eqn t (u T) v := by
      unfold eqn
      change Set.IccExtend hδ.le W t = _
      rw [Set.IccExtend_of_mem hδ.le W ht]
      exact hW ⟨t, ht⟩
    have hu₀ := atZero hT initial hp
    obtain ⟨z, hz, hl, _, he⟩ := exists_joined_mild_path hT hδ.le S K hS hK
      (intervalIntegrable_heatDuhamel_path ha hC K hc hKn) u v hu hv (atZero hδ.le _ hvEq)
      (fun t ht => hu₀.symm ▸ hp t ht) hvEq
    exact ⟨z, hz, fun t ht => by simpa only [hl 0 hT, hu₀, eqn] using he t ht, hl⟩
  obtain ⟨z, hz, hprefix⟩ := exists_global_path_of_uniform_extension hδ P first step
  have he (t : ℝ) (ht : 0 ≤ t) : eqn t initial z := by
    obtain ⟨T, hT, u, hp, hag⟩ := hprefix t
    exact transfer ht initial (hp t ⟨ht, hT.le⟩) (fun s hs => (hag s (hs.2.trans hT.le)).symm)
  exact ⟨K, C, hC, hc, hKn, hKrep, z, hz, atZero (T := 0) le_rfl initial (fun t ht => he t ht.1), he⟩

/-- Removing the polynomial weight leaves integrable frequency moments
through order k. -/
theorem integrable_moment_inverse_weighted_state {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ}
    (hm : Module.finrank ℝ V < 2 * m) (k : ℕ) (U : Lp E 2 (volume : Measure V)) :
    let f (x : V) := (((1 + ‖x‖) ^ (m+k) : ℝ))⁻¹ • U x
    ∀ j : ℕ, j ≤ k → Integrable (fun x => ‖x‖ ^ j * ‖f x‖) volume := by
  intro f j hj
  let b (x : V) := ‖x‖ ^ j * (((1 + ‖x‖) ^ (m+k) : ℝ))⁻¹
  have hb : MemLp b 2 volume := by
    apply (memLp_polynomialWeight_inv (V := V) hm).of_le (by dsimp [b]; fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (by dsimp [b]; positivity), Real.norm_of_nonneg (by positivity)]
    have hpow : ‖x‖ ^ j ≤ (1 + ‖x‖) ^ k :=
      (pow_le_pow_left₀ (norm_nonneg x) (by linarith : ‖x‖ ≤ 1 + ‖x‖) j).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) hj)
    unfold b
    rw [pow_add, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [← mul_assoc, inv_mul_cancel₀ (by positivity : (1 + ‖x‖) ^ m ≠ 0), one_mul] using hpow
  have h := hb.integrable_mul (Lp.memLp U).norm
  change Integrable (fun x => b x * ‖U x‖) volume at h
  have hn (x : V) : 0 ≤ (((1 + ‖x‖) ^ (m+k) : ℝ))⁻¹ := by positivity
  simpa only [b, f, norm_smul, Real.norm_of_nonneg (hn _), mul_assoc] using h

/-- Polynomially weighted Fourier L² data have a spatially differentiable
inverse transform to every order covered by the weight and dimension. -/
theorem contDiff_inverse_weighted_state {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ}
    (hm : Module.finrank ℝ V < 2 * m) (k : ℕ) (U : Lp E 2 (volume : Measure V)) :
    let f (x : V) := (((1 + ‖x‖) ^ (m+k) : ℝ))⁻¹ • U x
    ContDiff ℝ k (𝓕⁻ f) := by
  intro f
  have moments := integrable_moment_inverse_weighted_state hm k U
  have hfour : ContDiff ℝ k (𝓕 f) := Real.contDiff_fourier (N := (k : ℕ∞)) (fun j hj => moments j (by exact_mod_cast hj))
  have heq : 𝓕⁻ f = (𝓕 f) ∘ (fun x : V => -x) := funext (Real.fourierInv_eq_fourier_neg f)
  rw [heq]
  exact hfour.comp contDiff_id.neg

/-- Encode a physical Schwartz datum in the polynomially weighted restart
space. Removing the weight and Fourier inversion recover its original trace. -/
theorem exists_weighted_schwartz_initial {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (g : 𝓢(V, E)) (m : ℕ) :
    let w (x : V) := (1 + ‖x‖) ^ m
    ∃ U : Lp E 2 (volume : Measure V),
      (U : V → E) =ᵐ[volume] (fun x => w x • (𝓕 g) x) ∧
      (fun x => (w x)⁻¹ • U x) =ᵐ[volume] ((𝓕 g : 𝓢(V, E)) : V → E) ∧
      𝓕⁻ (fun x => (w x)⁻¹ • U x) = (g : V → E) := by
  intro w
  let G : 𝓢(V,E) := 𝓕 g
  let H := SchwartzMap.smulLeftCLM E (fun x : V => (1 + ‖x‖ ^ 2) ^ (m : ℝ)) G
  have hH (x : V) : H x = ((1 + ‖x‖ ^ 2) ^ m : ℝ) • G x := by
    unfold H
    rw [SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_one_add_norm_sq_rpow V (m : ℝ)),
      Real.rpow_natCast]
  have hw (x : V) : 0 < w x := by dsimp [w]; positivity
  have hi : MemLp (fun x => w x • G x) 2 volume := by
    have hc := (H.memLp 2 volume).const_smul ((2 : ℝ) ^ m)
    apply hc.of_le (by dsimp [w]; fun_prop)
    filter_upwards with x
    change ‖w x • G x‖ ≤ ‖((2 : ℝ) ^ m) • H x‖
    rw [hH, smul_smul, norm_smul, norm_smul, Real.norm_of_nonneg (hw x).le,
      Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (‖x‖ - 1)]) m
  let U := hi.toLp (fun x => w x • G x)
  have he : (U : V → E) =ᵐ[volume] fun x => w x • G x := hi.coeFn_toLp
  have hu : (fun x => (w x)⁻¹ • U x) =ᵐ[volume] (G : V → E) := by
    filter_upwards [he] with x hx
    change (w x)⁻¹ • U x = G x
    rw [hx, smul_smul, inv_mul_cancel₀ (hw x).ne', one_smul]
  refine ⟨U, he, hu, ?_⟩
  funext x
  rw [Real.fourierInv_congr_ae hu x]
  change 𝓕⁻ ((𝓕 g : 𝓢(V, E)) : V → E) x = g x
  rw [← SchwartzMap.fourierInv_coe]
  simp

private theorem schwartz_inverse_mass_ne_top {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (hd : 1 < Module.finrank ℝ V)
    (g : 𝓢(V,E)) : (∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ) ≠ ⊤ := by
  let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
  have hi := integrable_schwartz_inverse_fourier_mass hd g
  have hn : ∀ᵐ x ∂(volume : Measure V), x ≠ 0 := by
    rw [ae_iff]
    simpa using (measure_singleton (μ := (volume : Measure V)) (0 : V))
  have heq : A₀ = ∫⁻ x, ‖‖(𝓕 g) x‖ / ‖x‖‖ₑ := by
    apply lintegral_congr_ae
    filter_upwards [hn] with x hx
    rw [Real.enorm_eq_ofReal (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr hx), ofReal_norm, ofReal_norm]
  exact heq.trans_ne hi.hasFiniteIntegral.ne

/-- For Schwartz initial data with small inverse mass, at each prescribed spatial order
the global mild evolution recovers the physical trace and has that spatial regularity. -/
private theorem global_schwartz_mild_with_trace {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {ν : ℝ} (hν : 0 < ν) (g : 𝓢(V, E)) (k : ℕ) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1 + ‖x‖) ^ (m + (k+1))
    let unweight (U : H) (x : V) := (w x)⁻¹ • U x
    let a := ν * (2 * Real.pi) ^ 2
    let σ : ℂ := -(2 * Real.pi) * Complex.I
    let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
    1 < Module.finrank ℝ V → ‖σ‖ * A₀.toReal < a →
    ∃ (initial : H) (K : ℝ → H →L[ℝ] H →L[ℝ] H) (C : ℝ), unweight initial =ᵐ[volume] ((𝓕 g : 𝓢(V,E)) : V → E) ∧ 0 ≤ C ∧ ContinuousOn K (Set.Ioi 0) ∧
      (∀ s > 0, ∀ Y Z : H, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹) ∧
      (∀ t > 0, ∀ Y Z : H, (K t Y Z : V → E) =ᵐ[volume] fun x =>
        σ • (Real.exp (-(a * t * ‖x‖ ^ 2)) • euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (unweight Y) (unweight Z) x))) ∧
      ∃ z : ℝ → H, Continuous z ∧ z 0 = initial ∧
        𝓕⁻ (unweight (z 0)) = (g : V → E) ∧
        (∀ t, ContDiff ℝ (k+1 : ℕ) (𝓕⁻ (unweight (z t)))) ∧
        ∀ t ≥ 0, z t = heatL2 (a*t) initial + ∫ s in 0..t, K (t-s) (z s) (z s) := by
  intro H w unweight a σ A₀ hd hsmall
  obtain ⟨initial, _, hrep, htrace⟩ := exists_weighted_schwartz_initial g (m+(k+1))
  have hmass : (∫⁻ x, ‖unweight initial x‖ₑ / ‖x‖ₑ) = A₀ := by
    apply lintegral_congr_ae
    filter_upwards [hrep] with x hx
    change ‖(w x)⁻¹ • initial x‖ₑ / ‖x‖ₑ = _
    rw [hx]
  have hfin : A₀ ≠ ⊤ := schwartz_inverse_mass_ne_top hd g
  have hwexp : m+k+1 = m+(k+1) := by omega
  have h := exists_global_euclidean_mild_solution hfreq hnorm (m := m+k) (by omega) hν initial
  simp only [hwexp] at h
  obtain ⟨K, C, hC, hc, hKn, hKrep, z, hz, hz₀, he⟩ := h (hmass.trans_ne hfin)
    (by change ‖σ‖ * (∫⁻ x, ‖unweight initial x‖ₑ / ‖x‖ₑ).toReal < a; rwa [hmass])
  refine ⟨initial, K, C, hrep, hC, hc, hKn, hKrep, z, hz, hz₀, ?_, ?_, he⟩
  · rw [hz₀]
    exact htrace
  · exact fun t => contDiff_inverse_weighted_state hm (k+1) (z t)

theorem exists_global_schwartz_mild_solution {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {ν : ℝ} (hν : 0 < ν) (g : 𝓢(V, E)) (k : ℕ) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1 + ‖x‖) ^ (m + (k+1))
    let unweight (U : H) (x : V) := (w x)⁻¹ • U x
    let a := ν * (2 * Real.pi) ^ 2
    let σ : ℂ := -(2 * Real.pi) * Complex.I
    let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
    1 < Module.finrank ℝ V → ‖σ‖ * A₀.toReal < a →
    ∃ (initial : H) (K : ℝ → H →L[ℝ] H →L[ℝ] H) (C : ℝ), 0 ≤ C ∧ ContinuousOn K (Set.Ioi 0) ∧
      (∀ s > 0, ∀ Y Z : H, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹) ∧
      (∀ t > 0, ∀ Y Z : H, (K t Y Z : V → E) =ᵐ[volume] fun x =>
        σ • (Real.exp (-(a * t * ‖x‖ ^ 2)) • euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (unweight Y) (unweight Z) x))) ∧
      ∃ z : ℝ → H, Continuous z ∧ z 0 = initial ∧
        𝓕⁻ (unweight (z 0)) = (g : V → E) ∧
        (∀ t, ContDiff ℝ (k+1 : ℕ) (𝓕⁻ (unweight (z t)))) ∧
        ∀ t ≥ 0, z t = heatL2 (a*t) initial + ∫ s in 0..t, K (t-s) (z s) (z s) := by
  intro H w unweight a σ A₀ hd hsmall
  obtain ⟨initial, K, C, _, rest⟩ := global_schwartz_mild_with_trace hfreq hnorm hm hν g k hd hsmall
  exact ⟨initial, K, C, rest⟩

/-- Lower a polynomial Fourier weight by an integer number of orders.
This bounded multiplier commutes with the free heat evolution. -/
theorem exists_lower_fourier_weight {V E : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure V) (k : ℕ) :
    ∃ L : Lp E 2 μ →L[ℝ] Lp E 2 μ,
      (∀ U, (L U : V → E) =ᵐ[μ] fun x => (((1 + ‖x‖) ^ k : ℝ))⁻¹ • U x) ∧
      ∀ t U, L (heatL2 t U) = heatL2 t (L U) := by
  let b (x : V) := (((1 + ‖x‖) ^ k : ℝ))⁻¹
  have hb : MemLp b ⊤ μ := by
    refine memLp_top_of_bound (by dsimp [b]; fun_prop) 1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by dsimp [b]; positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
  let B : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let L := B.holderL μ ⊤ 2 2 (hb.toLp b)
  have hrep (U : Lp E 2 μ) : (L U : V → E) =ᵐ[μ] fun x => b x • U x := by
    filter_upwards [B.coeFn_holder (r := 2) (hb.toLp b) U, hb.coeFn_toLp] with x hx hbx
    change (B.holder 2 (hb.toLp b) U : V → E) x = _
    rw [hx, hbx]
    rfl
  refine ⟨L, hrep, fun t U => ?_⟩
  apply Lp.ext
  filter_upwards [hrep (heatL2 t U), heatL2_ae_eq t U, heatL2_ae_eq t (L U), hrep U]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_comm]

/-- At every time, lowering the Sobolev weight leaves the underlying
unweighted Fourier amplitude unchanged almost everywhere. -/
theorem lower_fourier_weight_unweight {V E : Type*}
    [SeminormedAddCommGroup V] [MeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure V} {k : ℕ}
    (L : Lp E 2 μ →L[ℝ] Lp E 2 μ)
    (hL : ∀ U, (L U : V → E) =ᵐ[μ] fun x => (((1 + ‖x‖) ^ k : ℝ))⁻¹ • U x)
    (m : ℕ) (U : Lp E 2 μ) :
    (fun x => (((1 + ‖x‖) ^ m : ℝ))⁻¹ • L U x) =ᵐ[μ]
      fun x => (((1 + ‖x‖) ^ (m+k) : ℝ))⁻¹ • U x := by
  filter_upwards [hL U] with x hx
  simp only [hx, smul_smul, pow_add, mul_inv]

/-- The nonlinearity at two weighted orders represents the same physical
convolution, so lowering the weight intertwines the positive-time kernels. -/
theorem lower_fourier_weight_kernel {V E : Type*}
    [NormedAddCommGroup V] [MeasurableSpace V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    (frequency : V → E) (σ : ℂ) (a : ℝ) (m k : ℕ)
    (L : Lp E 2 μ →L[ℝ] Lp E 2 μ)
    (hL : ∀ U, (L U : V → E) =ᵐ[μ] fun x => (((1 + ‖x‖) ^ k : ℝ))⁻¹ • U x) :
    let H := Lp E 2 μ
    let w (n : ℕ) (x : V) := (1 + ‖x‖) ^ n
    let symbol (n : ℕ) (t : ℝ) (Y Z : H) (x : V) :=
      σ • (Real.exp (-(a*t*‖x‖^2)) • euclideanLeray (frequency x)
        (w n x • euclideanFourierDivergence μ frequency
          (fun y => (w n y)⁻¹ • Y y) (fun y => (w n y)⁻¹ • Z y) x))
    ∀ (low high : ℝ → H →L[ℝ] H →L[ℝ] H),
      (∀ t > 0, ∀ Y Z, (low t Y Z : V → E) =ᵐ[μ] symbol m t Y Z) →
      (∀ t > 0, ∀ Y Z, (high t Y Z : V → E) =ᵐ[μ] symbol (m+k) t Y Z) →
      ∀ t > 0, ∀ Y Z, L (high t Y Z) = low t (L Y) (L Z) := by
  intro H w symbol low high hlo hhi t ht Y Z
  have hc := euclideanFourierDivergence_congr μ frequency
    (lower_fourier_weight_unweight L hL m Y) (lower_fourier_weight_unweight L hL m Z)
  apply Lp.ext
  filter_upwards [hL (high t Y Z), hhi t ht Y Z, hlo t ht (L Y) (L Z)] with x he hh hl
  rw [he, hh, hl]
  unfold symbol
  rw [hc, smul_comm _ σ, smul_comm _ (Real.exp _)]
  congr 2
  let q := euclideanFourierDivergence μ frequency
    (fun y => (w (m+k) y)⁻¹ • Y y) (fun y => (w (m+k) y)⁻¹ • Z y) x
  have hlr (r : ℝ) (v : E) : euclideanLeray (frequency x) (r • v) =
      r • euclideanLeray (frequency x) v := by
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact euclideanLeray_real_smul (frequency x) v r
  change (w k x)⁻¹ • euclideanLeray (frequency x) (w (m+k) x • q) =
    euclideanLeray (frequency x) (w m x • q)
  rw [hlr, hlr, smul_smul]
  congr 1
  dsimp [w]
  rw [pow_add, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

/-- A weight change commuting with heat and the positive-time kernels
takes a global mild path to a mild path at the lower order. -/
theorem map_global_mild_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (S : ℝ → E →L[ℝ] E) (L : E →L[ℝ] E)
    (low high : ℝ → E →L[ℝ] E →L[ℝ] E)
    (hS : ∀ t ≥ 0, ∀ U, L (S t U) = S t (L U))
    (hK : ∀ t > 0, ∀ Y Z, L (high t Y Z) = low t (L Y) (L Z))
    (z : ℝ → E) (initial : E)
    (hi : ∀ t ≥ 0, IntervalIntegrable (fun s => high (t-s) (z s) (z s)) volume 0 t)
    (hz : ∀ t ≥ 0, z t = S t initial + ∫ s in 0..t, high (t-s) (z s) (z s)) :
    ∀ t ≥ 0, L (z t) = S t (L initial) + ∫ s in 0..t, low (t-s) (L (z s)) (L (z s)) := by
  intro t ht
  have he := congrArg L (hz t ht)
  rw [map_add, hS t ht, ← ContinuousLinearMap.intervalIntegral_comp_comm L (hi t ht)] at he
  refine he.trans (congrArg (S t (L initial) + ·) ?_)
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    ← restrict_Ioo_eq_restrict_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hK (t-s) (sub_pos.mpr hs.2) (z s) (z s)

/-- Two continuous global mild paths with the same initial value and
heat and Duhamel operators agree on the nonnegative time axis. -/
theorem eqOn_global_mild_paths {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (S : ℝ → E →L[ℝ] E) (K : ℝ → E →L[ℝ] E →L[ℝ] E)
    (hc : ContinuousOn K (Set.Ioi 0))
    (hKn : ∀ s > 0, ∀ y z, ‖K s y z‖ ≤ C * ‖y‖ * ‖z‖ * (Real.sqrt (a*s))⁻¹)
    (hS : ∀ d ≥ 0, ∀ b ≥ 0, ∀ y, S d (S b y) = S (d+b) y)
    (hK : ∀ d ≥ 0, ∀ b > 0, ∀ y, S d (K b y y) = K (d+b) y y)
    (u v : ℝ → E) (hu : Continuous u) (hv : Continuous v) (initial : E)
    (hue : ∀ t ≥ 0, u t = S t initial + ∫ s in 0..t, K (t-s) (u s) (u s))
    (hve : ∀ t ≥ 0, v t = S t initial + ∫ s in 0..t, K (t-s) (v s) (v s)) :
    Set.EqOn u v (Set.Ici 0) := by
  intro T hT
  change 0 ≤ T at hT
  let U : C(Set.Icc (0 : ℝ) T, E) := ⟨fun s => u s, hu.comp continuous_subtype_val⟩
  let V : C(Set.Icc (0 : ℝ) T, E) := ⟨fun s => v s, hv.comp continuous_subtype_val⟩
  let M := max ‖U‖ ‖V‖
  have hM : 0 ≤ M := (norm_nonneg U).trans (le_max_left ..)
  let d := Real.sqrt a / (16 * (C + 1) * (M + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hs : 2 * (C * (2 * Real.sqrt (d^2) / Real.sqrt a)) * M < 1 := by
    rw [Real.sqrt_sq hd.le]
    have heq : 2 * (C * (2 * d / Real.sqrt a)) * M = C*M / (4*(C+1)*(M+1)) := by
      dsimp [d]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr ha), show C+1 ≠ 0 by positivity,
        show M+1 ≠ 0 by positivity]
      <;> ring
    rw [heq, div_lt_one (by positivity)]
    nlinarith [mul_nonneg hC hM]
  have restart (z : ℝ → E) (hz : Continuous z)
      (he : ∀ t ≥ 0, z t = S t initial + ∫ s in 0..t, K (t-s) (z s) (z s))
      (r : ℝ) (hr : r ∈ Set.Icc 0 T) (t : ℝ) (ht : t ∈ Set.Icc r T) :
      z t = S (t-r) (z r) + ∫ s in r..t, K (t-s) (z s) (z s) := by
    have hi := intervalIntegrable_heatDuhamel_path ha hC K hc hKn z hz
    exact mild_restart_identity hr.1 ht.1 S K z initial
      (by simpa using hS (t-r) (sub_nonneg.mpr ht.1) r hr.1 initial)
      (fun s hs => by
        simpa only [sub_add_sub_cancel] using hK (t-r) (sub_nonneg.mpr ht.1) (r-s) (sub_pos.mpr hs.2) (z s))
      (hi 0 r r le_rfl hr.1 le_rfl) (hi 0 t t le_rfl (hr.1.trans ht.1) le_rfl)
      (he r hr.1) (he t (hr.1.trans ht.1))
  have hinit : u 0 = v 0 := by simpa using (hue 0 le_rfl).trans (by simpa using (hve 0 le_rfl).symm)
  exact eqOn_restart_mild_paths ha hC hM (sq_pos_of_pos hd) hs S K hc hKn hu hv hinit
    (fun s h => (ContinuousMap.norm_coe_le_norm U ⟨s,h⟩).trans (le_max_left ..))
    (fun s h => (ContinuousMap.norm_coe_le_norm V ⟨s,h⟩).trans (le_max_right ..))
    (restart u hu hue) (restart v hv hve) ⟨hT, le_rfl⟩

open scoped BoundedContinuousFunction in
/-- Removing a square-integrable frequency weight and inverting Fourier
gives a path continuous in the uniform norm and jointly in time and space. -/
theorem continuous_inverse_weighted_path {T V E : Type*}
    [TopologicalSpace T] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {b : V → ℝ} (hb : MemLp b 2 volume)
    {z : T → Lp E 2 (volume : Measure V)} (hz : Continuous z) :
    (∃ u : T → V →ᵇ E, Continuous u ∧ ∀ t x,
      u t x = 𝓕⁻ (fun y => b y • z t y) x) ∧
    Continuous (fun p : T × V => 𝓕⁻ (fun y => b y • z p.1 y) p.2) := by
  obtain ⟨B, hc, hrep⟩ := exists_lipschitz_L2_to_L1_multiplier (E := E) hb
  let u (t : T) := Real.Lp.fourierTransformInvCLM V E (B (z t))
  have hu : Continuous u := (Real.Lp.fourierTransformInvCLM V E).continuous.comp
    (hc.continuous.comp hz)
  have heq (t : T) (x : V) : u t x = 𝓕⁻ (fun y => b y • z t y) x := by
    simpa only [u, Real.Lp.fourierTransformInvCLM_apply, Real.Lp.fourierTransformInv_apply] using
      Real.fourierInv_congr_ae (hrep (z t)) x
  refine ⟨⟨u, hu, heq⟩, ?_⟩
  exact ((hu.comp continuous_fst).eval continuous_snd).congr (fun p => heq p.1 p.2)

set_option backward.isDefEq.respectTransparency false in
open scoped BoundedContinuousFunction in
/-- Each spatial derivative of Fourier inversion is a bounded real-linear
map from a sufficiently high weighted Fourier space to bounded continuous
multilinear fields in the uniform norm. -/
theorem exists_inverse_spatial_derivative_operator {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (hm : Module.finrank ℝ V < 2*m) (n : ℕ) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1+‖x‖)^(m+n)
    ∃ B : H →L[ℝ] (V →ᵇ (V [×n]→L[ℝ] E)), ∀ U p,
      B U p = iteratedFDeriv ℝ n (𝓕⁻ (fun x => (w x)⁻¹ • U x)) p := by
  intro H w
  let G := V [×n]→L[ℝ] E
  let _ : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] G) := inferInstance
  let L := -(innerSL ℝ (E := V))
  let c := (-(2 * (Real.pi : ℂ) * Complex.I))^n
  let M (x : V) : E →L[ℝ] G := c • ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin n => V) E
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMapLRight (fun _ => L x))
  let A (x : V) := (w x)⁻¹ • M x
  have hM (x : V) (z : E) : M x z = VectorFourier.fourierPowSMulRight L (fun _ => z) x n := rfl
  have hMc : Continuous M := by
    unfold M
    apply Continuous.fun_const_smul
    apply (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin n => V) E).continuous.comp
    exact (map_continuous _).comp (continuous_pi (fun _ => L.continuous))
  have hA : MemLp A 2 volume := by
    let C := (2 * Real.pi * ‖L‖)^n
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hc : Continuous A := (show Continuous (fun x : V => (w x)⁻¹) by exact (show Continuous w by dsimp [w]; fun_prop).inv₀ (fun x => by dsimp [w]; positivity)).smul hMc
    apply ((memLp_polynomialWeight_inv (V := V) hm).const_mul C).of_le hc.aestronglyMeasurable
    filter_upwards with x
    have hMx : ‖M x‖ ≤ C * ‖x‖^n := (M x).opNorm_le_bound (by positivity) (fun z => by
      rw [hM]; exact VectorFourier.norm_fourierPowSMulRight_le L _ x n)
    have hw : (w x)⁻¹ * ‖x‖^n ≤ (((1+‖x‖)^m : ℝ))⁻¹ := by
      dsimp [w]
      rw [pow_add, mul_inv, mul_assoc]
      apply mul_le_of_le_one_right (by positivity)
      rw [inv_mul_le_iff₀ (by positivity)]
      simpa only [one_mul, mul_one] using pow_le_pow_left₀ (norm_nonneg x) (by linarith : ‖x‖ ≤ 1+‖x‖) n
    change ‖(w x)⁻¹ • M x‖ ≤ ‖C * (((1+‖x‖)^m : ℝ))⁻¹‖
    rw [norm_smul, Real.norm_of_nonneg (by dsimp [w]; positivity), Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (w x)⁻¹ * (C * ‖x‖^n) := mul_le_mul_of_nonneg_left hMx (by dsimp [w]; positivity)
      _ = C * ((w x)⁻¹ * ‖x‖^n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw hC
  let ev := (ContinuousLinearMap.apply ℝ G (E := E)).flip
  let T := ev.holderL volume 2 2 1 (hA.toLp A)
  let B := ((Real.Lp.fourierTransformInvCLM V G).restrictScalars ℝ).comp T
  refine ⟨B, ?_⟩
  intro U p
  let f (x : V) := (w x)⁻¹ • U x
  have hf : AEStronglyMeasurable f volume := (show Measurable (fun x : V => (w x)⁻¹) by dsimp [w]; fun_prop).aestronglyMeasurable.smul (Lp.memLp U).aestronglyMeasurable
  have hd : iteratedFDeriv ℝ n (𝓕⁻ f) = 𝓕⁻ (fun x => VectorFourier.fourierPowSMulRight L f x n) :=
    VectorFourier.iteratedFDeriv_fourierIntegral L (N := (n : ℕ∞))
      (fun j hj => integrable_moment_inverse_weighted_state hm n U j (by exact_mod_cast hj)) hf le_rfl
  have he : (T U : V → G) =ᵐ[volume] fun x => VectorFourier.fourierPowSMulRight L f x n := by
    filter_upwards [ev.coeFn_holder (r := 1) (hA.toLp A) U, hA.coeFn_toLp] with x hx hAx
    change ev.holder 1 (hA.toLp A) U x = _
    rw [hx, hAx]
    change (w x)⁻¹ • M x (U x) = M x ((w x)⁻¹ • U x)
    rw [map_smul]
  change ((Real.Lp.fourierTransformInvCLM V G) (T U)) p = iteratedFDeriv ℝ n (𝓕⁻ f) p
  rw [hd, Real.Lp.fourierTransformInvCLM_apply, Real.Lp.fourierTransformInv_apply]
  exact Real.fourierInv_congr_ae he p


/-- One global physical inverse Fourier path has all spatial derivatives at every nonnegative time. -/
private theorem global_smooth_mild_with_fourier_trace {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {ν : ℝ} (hν : 0 < ν) (g : 𝓢(V, E)) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1 + ‖x‖) ^ (m + 1)
    let unweight (U : H) (x : V) := (w x)⁻¹ • U x
    let a := ν * (2 * Real.pi) ^ 2
    let σ : ℂ := -(2 * Real.pi) * Complex.I
    let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
    1 < Module.finrank ℝ V → ‖σ‖ * A₀.toReal < a →
    ∃ (initial : H) (K : ℝ → H →L[ℝ] H →L[ℝ] H) (C : ℝ),
      unweight initial =ᵐ[volume] ((𝓕 g : 𝓢(V,E)) : V → E) ∧ 0 ≤ C ∧ ContinuousOn K (Set.Ioi 0) ∧
      (∀ s > 0, ∀ Y Z : H, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹) ∧
      (∀ t > 0, ∀ Y Z : H, (K t Y Z : V → E) =ᵐ[volume] fun x =>
        σ • (Real.exp (-(a * t * ‖x‖ ^ 2)) • euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (unweight Y) (unweight Z) x))) ∧
      ∃ z : ℝ → H, Continuous z ∧ z 0 = initial ∧
        𝓕⁻ (unweight (z 0)) = (g : V → E) ∧
        Continuous (fun p : ℝ × V => 𝓕⁻ (unweight (z p.1)) p.2) ∧
        (∀ n : ℕ, ∃ Z : ℝ → H, Continuous Z ∧ ∀ t ≥ 0, unweight (z t) =ᵐ[volume]
          fun x => (((1+‖x‖)^(m+1+n) : ℝ))⁻¹ • Z t x) ∧
        (∀ n, ContinuousOn (fun p : ℝ × V => iteratedFDeriv ℝ n (𝓕⁻ (unweight (z p.1))) p.2)
          (Set.Ici 0 ×ˢ Set.univ)) ∧
        (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (𝓕⁻ (unweight (z t)))) ∧
        ∀ t ≥ 0, z t = heatL2 (a*t) initial + ∫ s in 0..t, K (t-s) (z s) (z s) := by
  intro H w unweight a σ A₀ hd hsmall
  obtain ⟨i, K, C, hi, hC, hc, hKn, hKr, z, hz, hz₀, htrace, _, he⟩ :=
    global_schwartz_mild_with_trace hfreq hnorm hm hν g 0 hd hsmall
  have hb : MemLp (fun x : V => (w x)⁻¹) 2 volume := memLp_polynomialWeight_inv (by omega)
  have ha : 0 < a := by dsimp [a]; positivity
  let S (d : ℝ) : H →L[ℝ] H := heatL2CLM (a*d)
  have hS (d : ℝ) (hd : 0 ≤ d) (b : ℝ) (hb : 0 ≤ b) (y : H) :
      S d (S b y) = S (d+b) y := by
    change heatL2 (a*d) (heatL2 (a*b) y) = heatL2 (a*(d+b)) y
    rw [mul_add, heatL2_add_time (mul_nonneg ha.le hd) (mul_nonneg ha.le hb)]
  have hK (d : ℝ) (hd : 0 ≤ d) (b : ℝ) (hb : 0 < b) (y : H) :
      S d (K b y y) = K (d+b) y y := by
    apply heatL2_comp_of_fourierSymbol ha.le (fun t => K t y y)
      (fun x => σ • euclideanLeray (frequency x)
        (w x • euclideanFourierDivergence volume frequency (unweight y) (unweight y) x)) _ hd hb
    intro t ht
    filter_upwards [hKr t ht y y] with x hx
    exact hx.trans (smul_comm _ _ _)
  have lifts (n : ℕ) : ∃ Z : ℝ → H, Continuous Z ∧ ∀ t ≥ 0, unweight (z t) =ᵐ[volume]
      fun x => (((1+‖x‖)^(m+1+n) : ℝ))⁻¹ • Z t x := by
    obtain ⟨j, J, D, hj, hD, hJc, hJn, hJr, v, hv, _, _, _, hvEq⟩ :=
      global_schwartz_mild_with_trace hfreq hnorm hm hν g n hd hsmall
    have hexp : m + (n+1) = m+1+n := by omega
    simp only [hexp] at hj hJr
    obtain ⟨L, hL, hheat⟩ := exists_lower_fourier_weight (E := E) (volume : Measure V) n
    have hkmap := lower_fourier_weight_kernel volume frequency σ a (m+1) n L hL K J hKr hJr
    have hinit : L j = i := by
      have hh := ((lower_fourier_weight_unweight L hL (m+1) j).trans hj).trans hi.symm
      apply Lp.ext
      filter_upwards [hh] with x hx
      have hw : w x ≠ 0 := by dsimp [w]; positivity
      change (w x)⁻¹ • L j x = (w x)⁻¹ • i x at hx
      simpa only [smul_smul, mul_inv_cancel₀ hw, one_smul] using congrArg (fun y : E => w x • y) hx
    have hmapped := map_global_mild_path S L K J (fun d _ y => hheat (a*d) y) hkmap v j
      (fun d hd => intervalIntegrable_heatDuhamel_path ha hD J hJc hJn v hv 0 d d le_rfl hd le_rfl) hvEq
    rw [hinit] at hmapped
    have hag := eqOn_global_mild_paths ha hC S K hc hKn hS hK z (fun d => L (v d))
      hz (L.continuous.comp hv) i he hmapped
    refine ⟨v, hv, fun t ht => ?_⟩
    have hh : z t = L (v t) := hag ht
    rw [hh]
    exact lower_fourier_weight_unweight L hL (m+1) (v t)
  have reg (n : ℕ) :
      (∀ t ≥ 0, ContDiff ℝ n (𝓕⁻ (unweight (z t)))) ∧
      ContinuousOn (fun p : ℝ × V => iteratedFDeriv ℝ n (𝓕⁻ (unweight (z p.1))) p.2)
        (Set.Ici 0 ×ˢ Set.univ) := by
    obtain ⟨v, hv, hrep⟩ := lifts n
    have hphys (t : ℝ) (ht : 0 ≤ t) := funext (Real.fourierInv_congr_ae (hrep t ht))
    refine ⟨fun t ht => (hphys t ht) ▸ contDiff_inverse_weighted_state (m := m+1) (by omega) n (v t), ?_⟩
    obtain ⟨B, hB⟩ := exists_inverse_spatial_derivative_operator (V := V) (E := E)
      (m := m+1) (by omega) n
    have hcont := (((B.continuous.comp hv).comp continuous_fst).eval (continuous_snd (X := ℝ) (Y := V)))
    apply hcont.continuousOn.congr
    intro p hp
    change iteratedFDeriv ℝ n (𝓕⁻ (unweight (z p.1))) p.2 = B (v p.1) p.2
    rw [hphys p.1 hp.1, hB]
  exact ⟨i, K, C, hi, hC, hc, hKn, hKr, z, hz, hz₀, htrace, (continuous_inverse_weighted_path hb hz).2,
    lifts, fun n => (reg n).2, fun t ht => contDiff_infty.mpr (fun n => (reg n).1 t ht), he⟩

theorem exists_continuous_spatially_smooth_global_mild_solution {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {ν : ℝ} (hν : 0 < ν) (g : 𝓢(V, E)) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1 + ‖x‖) ^ (m + 1)
    let unweight (U : H) (x : V) := (w x)⁻¹ • U x
    let a := ν * (2 * Real.pi) ^ 2
    let σ : ℂ := -(2 * Real.pi) * Complex.I
    let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
    1 < Module.finrank ℝ V → ‖σ‖ * A₀.toReal < a →
    ∃ (initial : H) (K : ℝ → H →L[ℝ] H →L[ℝ] H) (C : ℝ), 0 ≤ C ∧ ContinuousOn K (Set.Ioi 0) ∧
      (∀ s > 0, ∀ Y Z : H, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹) ∧
      (∀ t > 0, ∀ Y Z : H, (K t Y Z : V → E) =ᵐ[volume] fun x =>
        σ • (Real.exp (-(a * t * ‖x‖ ^ 2)) • euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (unweight Y) (unweight Z) x))) ∧
      ∃ z : ℝ → H, Continuous z ∧ z 0 = initial ∧
        𝓕⁻ (unweight (z 0)) = (g : V → E) ∧
        Continuous (fun p : ℝ × V => 𝓕⁻ (unweight (z p.1)) p.2) ∧
        (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (𝓕⁻ (unweight (z t)))) ∧
        ∀ t ≥ 0, z t = heatL2 (a*t) initial + ∫ s in 0..t, K (t-s) (z s) (z s) := by
  intro H w unweight a σ A₀ hd hsmall
  obtain ⟨i, K, C, _, hC, hc, hn, hr, z, hz, h₀, htrace, hj, _, _, hs, he⟩ := global_smooth_mild_with_fourier_trace hfreq hnorm hm hν g hd hsmall
  exact ⟨i, K, C, hC, hc, hn, hr, z, hz, h₀, htrace, hj, hs, he⟩

/-- One global physical inverse Fourier path has all spatial derivatives at every nonnegative time. -/
theorem exists_spatially_smooth_global_mild_solution {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {m : ℕ} (hm : Module.finrank ℝ V < 2 * m) {ν : ℝ} (hν : 0 < ν) (g : 𝓢(V, E)) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1 + ‖x‖) ^ (m + 1)
    let unweight (U : H) (x : V) := (w x)⁻¹ • U x
    let a := ν * (2 * Real.pi) ^ 2
    let σ : ℂ := -(2 * Real.pi) * Complex.I
    let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
    1 < Module.finrank ℝ V → ‖σ‖ * A₀.toReal < a →
    ∃ (initial : H) (K : ℝ → H →L[ℝ] H →L[ℝ] H) (C : ℝ), 0 ≤ C ∧ ContinuousOn K (Set.Ioi 0) ∧
      (∀ s > 0, ∀ Y Z : H, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹) ∧
      (∀ t > 0, ∀ Y Z : H, (K t Y Z : V → E) =ᵐ[volume] fun x =>
        σ • (Real.exp (-(a * t * ‖x‖ ^ 2)) • euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (unweight Y) (unweight Z) x))) ∧
      ∃ z : ℝ → H, Continuous z ∧ z 0 = initial ∧
        𝓕⁻ (unweight (z 0)) = (g : V → E) ∧
        (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (𝓕⁻ (unweight (z t)))) ∧
        ∀ t ≥ 0, z t = heatL2 (a*t) initial + ∫ s in 0..t, K (t-s) (z s) (z s) := by
  intro H w unweight a σ A₀ hd hsmall
  obtain ⟨i, K, C, hC, hc, hn, hr, z, hz, hz₀, htrace, _, hreg, he⟩ :=
    exists_continuous_spatially_smooth_global_mild_solution hfreq hnorm hm hν g hd hsmall
  exact ⟨i, K, C, hC, hc, hn, hr, z, hz, hz₀, htrace, hreg, he⟩

/-- At fixed frequency the Fourier divergence is a bounded bilinear map on
the unweighted L² classes. In particular it can be evaluated continuously
along a time path even though L² classes have no continuous point evaluation. -/
noncomputable def fourierDivergenceAtFrequencyCLM {V E : Type*}
    [MeasurableSpace V] [AddGroup V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant] (frequency : V → E) (x : V) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] E := by
  let H := Lp E 2 μ
  let B (u v : H) := euclideanFourierDivergence μ frequency u v x
  let L : H →ₗ[ℝ] H →ₗ[ℝ] E := LinearMap.mk₂ ℝ B
    (fun u v z => by
      unfold B
      rw [euclideanFourierDivergence_congr μ frequency (Lp.coeFn_add u v) EventuallyEq.rfl,
        euclideanFourierDivergence_add_left μ frequency (Lp.memLp u) (Lp.memLp v) (Lp.memLp z)]
      rfl)
    (fun r u z => by
      unfold B
      rw [euclideanFourierDivergence_congr μ frequency (Lp.coeFn_smul r u) EventuallyEq.rfl,
        euclideanFourierDivergence_smul_left]
      rfl)
    (fun u v z => by
      unfold B
      rw [euclideanFourierDivergence_congr μ frequency EventuallyEq.rfl (Lp.coeFn_add v z),
        euclideanFourierDivergence_add_right μ frequency (Lp.memLp u) (Lp.memLp v) (Lp.memLp z)]
      rfl)
    (fun r u z => by
      unfold B
      rw [euclideanFourierDivergence_congr μ frequency EventuallyEq.rfl (Lp.coeFn_smul r z),
        euclideanFourierDivergence_smul_right]
      rfl)
  have hbound (u v : H) : ‖L u v‖ ≤ ‖frequency x‖ * ‖u‖ * ‖v‖ := by
    rw [l2_norm_eq_sqrt (μ := μ) u, l2_norm_eq_sqrt (μ := μ) v, mul_assoc]
    exact norm_euclideanFourierDivergence_le_L2 μ frequency (Lp.memLp u) (Lp.memLp v) x
  exact L.mkContinuous₂ _ hbound

theorem continuous_fourier_divergence_at_frequency {V E : Type*}
    [MeasurableSpace V] [AddGroup V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant] (frequency : V → E) (x : V) :
    Continuous (fun p : Lp E 2 μ × Lp E 2 μ =>
      euclideanFourierDivergence μ frequency p.1 p.2 x) :=
  (fourierDivergenceAtFrequencyCLM μ frequency x).continuous₂

/-- Each projected forcing mode varies continuously along a continuous
weighted Fourier path, for any choice of its slice representatives. -/
theorem continuous_projected_mode_forcing {T V E : Type*}
    [TopologicalSpace T] [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant] (frequency : V → E)
    (k : ℕ) {z : T → Lp E 2 μ} (hz : Continuous z) {f : T → V → E}
    (hf : ∀ t, (fun y => (((1 + ‖y‖) ^ k : ℝ))⁻¹ • z t y) =ᵐ[μ] f t)
    (σ : ℂ) (x : V) : Continuous (fun t => σ • euclideanLeray (frequency x)
      (euclideanFourierDivergence μ frequency (f t) (f t) x)) := by
  obtain ⟨L, hL, _⟩ := exists_lower_fourier_weight (E := E) μ k
  have hc := (continuous_fourier_divergence_at_frequency μ frequency x).comp
    ((L.continuous.comp hz).prodMk (L.continuous.comp hz))
  have hd : Continuous (fun t => euclideanFourierDivergence μ frequency (f t) (f t) x) :=
    hc.congr fun t => congrFun (euclideanFourierDivergence_congr μ frequency
      ((hL (z t)).trans (hf t)) ((hL (z t)).trans (hf t))) x
  simp only [euclideanLeray_eq_starProjection]
  exact continuous_const.smul (((Submodule.span ℂ {frequency x})ᗮ.starProjection).continuous.comp hd)

/-- The integrating factor gives the time derivative of a Fourier mode with
continuous forcing, including its initial trace. -/
theorem exists_differentiable_heat_mode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E} (hF : Continuous F) (q : ℝ) (v : E) :
    ∃ u : ℝ → E, u 0 = v ∧ (∀ t, HasDerivAt u (F t - q • u t) t) ∧
      ∀ t, u t = Real.exp (-(q*t)) • v +
        ∫ s in 0..t, Real.exp (-(q*(t-s))) • F s := by
  let G (s : ℝ) := Real.exp (q*s) • F s
  have hc : Continuous G := by dsimp [G]; fun_prop
  let A (t : ℝ) := v + ∫ s in 0..t, G s
  let u (t : ℝ) := Real.exp (-(q*t)) • A t
  refine ⟨u, by simp [u, A], ?_, ?_⟩
  · intro t
    have hg := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hA : HasDerivAt A (G t) t := hg.const_add v
    have he : HasDerivAt (fun s : ℝ => Real.exp (-(q*s))) (Real.exp (-(q*t)) * -q) t := by
      simpa using (((hasDerivAt_id t).const_mul q).neg.exp)
    have h := he.smul hA
    have hcancel : Real.exp (-(q*t)) * Real.exp (q*t) = 1 := by rw [← Real.exp_add]; simp
    change HasDerivAt u _ t at h
    change HasDerivAt u (F t - q • (Real.exp (-(q*t)) • A t)) t
    change HasDerivAt u (Real.exp (-(q*t)) • (Real.exp (q*t) • F t) +
      (Real.exp (-(q*t)) * -q) • A t) t at h
    rw [smul_smul, hcancel, one_smul] at h
    simpa only [smul_smul, mul_neg, neg_smul, sub_eq_add_neg,
      mul_comm q] using h
  · intro t
    dsimp [u, A]
    rw [smul_add, ← intervalIntegral.integral_smul]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [G]
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring

/-- The component parallel to the frequency receives no contribution from
projected forcing, so it evolves by the scalar heat multiplier alone. -/
theorem longitudinal_heat_mode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] (ξ v : E) (q t : ℝ) {F : ℝ → E} (hc : Continuous F)
    (hperp : ∀ s, inner ℂ ξ (F s) = 0) :
    inner ℂ ξ (Real.exp (-(q*t)) • v +
        ∫ s in 0..t, Real.exp (-(q*(t-s))) • F s) =
      Real.exp (-(q*t)) • inner ℂ ξ v := by
  let L : E →L[ℝ] ℂ := (innerSL ℂ ξ).restrictScalars ℝ
  change L (_ + _) = _ • L v
  have hi : Continuous (fun s : ℝ => Real.exp (-(q*(t-s))) • F s) := by fun_prop
  rw [map_add, map_smul, ← ContinuousLinearMap.intervalIntegral_comp_comm L (hi.intervalIntegrable 0 t)]
  have he (s : ℝ) : L (Real.exp (-(q*(t-s))) • F s) = 0 := by
    rw [map_smul]
    change _ • inner ℂ ξ (F s) = 0
    rw [hperp, smul_zero]
  simp only [he, intervalIntegral.integral_zero, add_zero]

/-- A slice-wise mild Fourier formula has a representative whose modes solve
the projected differential equation at each time in the prescribed set. The convolution
is evaluated on the same representative that is differentiated. -/
theorem exists_classical_fourier_modes {V E : Type*}
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    (frequency : V → E) (k : ℕ) {z : ℝ → Lp E 2 μ} (hz : Continuous z)
    {f : ℝ → V → E} (hf : ∀ t, (fun y => (((1 + ‖y‖) ^ k : ℝ))⁻¹ • z t y) =ᵐ[μ] f t)
    (σ : ℂ) (a : ℝ) (I : Set ℝ) (initial : V → E)
    (hmild : ∀ t ∈ I, ∀ᵐ x ∂μ, f t x =
      Real.exp (-(a*t*‖x‖^2)) • initial x +
        ∫ s in 0..t, Real.exp (-(a*(t-s)*‖x‖^2)) •
          (σ • euclideanLeray (frequency x) (euclideanFourierDivergence μ frequency (f s) (f s) x))) :
    ∃ u : ℝ → V → E, u 0 = initial ∧
      (∀ t ∈ I, u t =ᵐ[μ] f t) ∧
      (∀ t x, inner ℂ (frequency x) (u t x) =
        Real.exp (-((a*‖x‖^2)*t)) • inner ℂ (frequency x) (initial x)) ∧
      ∀ t ∈ I, ∀ x, HasDerivAt (fun s => u s x)
        (σ • euclideanLeray (frequency x) (euclideanFourierDivergence μ frequency (u t) (u t) x) -
          (a*‖x‖^2) • u t x) t := by
  let F (x : V) (t : ℝ) := σ • euclideanLeray (frequency x)
    (euclideanFourierDivergence μ frequency (f t) (f t) x)
  have hc (x : V) : Continuous (F x) := continuous_projected_mode_forcing μ frequency k hz hf σ x
  choose v hv₀ hvDer hvEq using fun x => exists_differentiable_heat_mode (hc x) (a*‖x‖^2) (initial x)
  let u (t : ℝ) (x : V) := v x t
  have hrep (t : ℝ) (ht : t ∈ I) : u t =ᵐ[μ] f t := by
    filter_upwards [hmild t ht] with x hx
    change v x t = f t x
    rw [hvEq, hx]
    simp only [F, mul_right_comm a (‖x‖^2)]
  refine ⟨u, funext hv₀, hrep, ?_, ?_⟩
  · intro t x
    change inner ℂ (frequency x) (v x t) = _
    rw [hvEq]
    apply longitudinal_heat_mode _ _ _ _ (hc x)
    intro s
    dsimp only [F]
    rw [inner_smul_right, euclideanLeray_eq_starProjection]
    have hp := ((Submodule.span ℂ {frequency x})ᗮ).starProjection_apply_mem
      (euclideanFourierDivergence μ frequency (f s) (f s) x)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp hp, mul_zero]
  intro t ht x
  have heq := hrep t ht
  rw [euclideanFourierDivergence_congr μ frequency heq heq]
  exact hvDer x t

/-- The global weighted mild path admits a single Fourier representative solving
the projected mode ODE at every nonnegative time and every frequency. -/
theorem global_mild_path_has_classical_fourier_modes {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) {m : ℕ} {a : ℝ} (ha : 0 < a)
    (σ : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (initial : Lp E 2 (volume : Measure V))
    (initialMode : V → E)
    (hinit : (fun x => (((1 + ‖x‖) ^ m : ℝ))⁻¹ • initial x) =ᵐ[volume] initialMode)
    (z : ℝ → Lp E 2 (volume : Measure V)) (hz : Continuous z)
    (K : ℝ → Lp E 2 (volume : Measure V) →L[ℝ] Lp E 2 (volume : Measure V) →L[ℝ]
      Lp E 2 (volume : Measure V))
    (hK : ContinuousOn K (Set.Ioi 0))
    (hKn : ∀ s > 0, ∀ Y Z, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a * s))⁻¹)
    (hKrep : ∀ t > 0, ∀ Y Z, (K t Y Z : V → E) =ᵐ[volume] fun x =>
      Real.exp (-(a * t * ‖x‖ ^ 2)) • (σ • euclideanLeray (frequency x)
        (((1 + ‖x‖) ^ m : ℝ) • euclideanFourierDivergence volume frequency
          (fun y => (((1 + ‖y‖) ^ m : ℝ))⁻¹ • Y y)
          (fun y => (((1 + ‖y‖) ^ m : ℝ))⁻¹ • Z y) x)))
    (hU : ∀ t ≥ 0, z t = heatL2 (a*t) initial + ∫ s in 0..t, K (t-s) (z s) (z s)) :
    let w (x : V) := (1 + ‖x‖) ^ m
    ∃ u : ℝ → V → E, u 0 = initialMode ∧
      (∀ t ≥ 0, u t =ᵐ[volume] fun x => (w x)⁻¹ • z t x) ∧
      (∀ t x, inner ℂ (frequency x) (u t x) = Real.exp (-((a*‖x‖^2)*t)) •
        inner ℂ (frequency x) (initialMode x)) ∧
      ∀ t ≥ 0, ∀ x, HasDerivAt (fun s => u s x)
        (σ • euclideanLeray (frequency x) (euclideanFourierDivergence volume frequency (u t) (u t) x) -
          (a*‖x‖^2) • u t x) t := by
  intro w
  let f (t : ℝ) (x : V) := (w x)⁻¹ • z t x
  apply exists_classical_fourier_modes volume frequency m hz (f := f) (fun _ => EventuallyEq.rfl)
    σ a (Set.Ici 0)
  intro T hT
  change 0 ≤ T at hT
  let U : C(Set.Icc (0 : ℝ) T, Lp E 2 (volume : Measure V)) := ⟨fun s => z s, hz.comp continuous_subtype_val⟩
  have hext (s : ℝ) (hs : s ∈ Set.Icc 0 T) : Set.IccExtend hT U s = z s :=
    Set.IccExtend_of_mem hT U hs
  have he (t : Set.Icc (0 : ℝ) T) : U t = heatL2 (a*t) initial +
      ∫ s in 0..(t : ℝ), K ((t : ℝ)-s) (Set.IccExtend hT U s) (Set.IccExtend hT U s) := by
    change z t = _
    rw [hU t t.property.1]
    congr 1
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le t.property.1]
    intro s hs
    dsimp only
    rw [hext s ⟨hs.1, hs.2.trans t.property.2⟩]
  obtain ⟨g, _, hrep, hmode⟩ := exists_euclidean_mild_frequency_rep hfreq ha hT σ hC
    initial U K hK hKn hKrep he
  have hfg (s : ℝ) (hs : s ∈ Set.Icc 0 T) : f s =ᵐ[volume] fun x => g (s,x) := by
    have hh := hrep s
    rw [hext s hs] at hh
    exact hh
  have ht : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  filter_upwards [hfg T ht, hmode ⟨T, ht⟩, hinit] with x hx hxe hix
  change (w x)⁻¹ • initial x = initialMode x at hix
  rw [hx, hxe, ← hix]
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hT]
  intro s hs
  dsimp only
  rw [euclideanFourierDivergence_congr volume frequency (hfg s hs) (hfg s hs)]

/-- Polynomial decay of the quadratic forcing at every output frequency.
Each input carries a Fourier weight and the constant is independent of the
output frequency and the choice of slice representatives. -/
theorem weighted_fourier_divergence_bound {V E : Type*}
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant] (frequency : V → E)
    (k : ℕ) (U W : Lp E 2 μ) {f g : V → E}
    (hf : f =ᵐ[μ] fun y => (((1 + ‖y‖)^k : ℝ))⁻¹ • U y)
    (hg : g =ᵐ[μ] fun y => (((1 + ‖y‖)^k : ℝ))⁻¹ • W y) (x : V) :
    ‖euclideanFourierDivergence μ frequency f g x‖ ≤
      ‖frequency x‖ * (((1 + ‖x‖)^k : ℝ))⁻¹ * (‖U‖ * ‖W‖) := by
  let w (y : V) := (1 + ‖y‖)^k
  have hw (y : V) : 0 < w y := by dsimp [w]; positivity
  have hsub (y : V) : w x ≤ w y * w (x-y) := by
    unfold w
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h := norm_add_le (x-y) y
    rw [sub_add_cancel] at h
    nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg (x-y))]
  obtain ⟨L, hL, _⟩ := exists_lower_fourier_weight (E := E) μ k
  have hf₂ := (Lp.memLp (L U)).ae_eq ((hL U).trans hf.symm)
  have hg₂ := (Lp.memLp (L W)).ae_eq ((hL W).trans hg.symm)
  have hpair : (∫ y, ‖f y‖ * ‖g (x-y)‖ ∂μ) ≤
      (w x)⁻¹ * (∫ y, ‖U y‖ * ‖W (x-y)‖ ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
      ((integrable_convolutionAmplitude μ (Lp.memLp U) (Lp.memLp W) x).const_mul _)
    have hshift := (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hg
    filter_upwards [hf, hshift] with y hy hy'
    change g (x-y) = (w (x-y))⁻¹ • W (x-y) at hy'
    change f y = (w y)⁻¹ • U y at hy
    change ‖f y‖ * ‖g (x-y)‖ ≤ (w x)⁻¹ * (‖U y‖ * ‖W (x-y)‖)
    rw [hy, hy', norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hw y).le),
      Real.norm_of_nonneg (inv_nonneg.mpr (hw (x-y)).le)]
    calc
      _ = (w y * w (x-y))⁻¹ * (‖U y‖ * ‖W (x-y)‖) := by rw [mul_inv_rev]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ (hw x) (hsub y)) (by positivity)
  have hh := convolution_amplitude_le_L2 μ (Lp.memLp U) (Lp.memLp W) x
  rw [← l2_norm_eq_sqrt U, ← l2_norm_eq_sqrt W] at hh
  calc
    _ ≤ _ := norm_euclideanFourierDivergence_le_convolution μ frequency hf₂ hg₂ x
    _ ≤ ‖frequency x‖ * ((w x)⁻¹ * (‖U‖ * ‖W‖)) :=
      mul_le_mul_of_nonneg_left (hpair.trans (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (hw x).le))) (norm_nonneg _)
    _ = _ := by rw [mul_assoc]

theorem weighted_projected_mode_bound {V E : Type*}
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant] (frequency : V → E)
    (k : ℕ) (U W : Lp E 2 μ) {f g : V → E}
    (hf : f =ᵐ[μ] fun y => (((1 + ‖y‖)^k : ℝ))⁻¹ • U y)
    (hg : g =ᵐ[μ] fun y => (((1 + ‖y‖)^k : ℝ))⁻¹ • W y) (x : V) :
    ‖euclideanLeray (frequency x) (euclideanFourierDivergence μ frequency f g x)‖ ≤
      ‖frequency x‖ * (((1 + ‖x‖)^k : ℝ))⁻¹ * (‖U‖ * ‖W‖) := by
  rw [euclideanLeray_eq_starProjection]
  exact ((Submodule.span ℂ {frequency x})ᗮ.norm_starProjection_apply_le _).trans
    (weighted_fourier_divergence_bound μ frequency k U W hf hg x)

/-- Locally uniform integrability of each Fourier moment permits spatial
differentiation of every order, jointly continuously up to the initial time. -/
theorem inverse_smooth_of_dominated_moments {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℝ → V → E} (hm : ∀ t ≥ 0, AEStronglyMeasurable (F t) volume)
    (hc : ∀ x, ContinuousOn (fun t => F t x) (Set.Ici 0))
    (hb : ∀ T ≥ 0, ∀ n : ℕ, ∃ b : V → ℝ, Integrable b volume ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x, ‖x‖^n * ‖F t x‖ ≤ b x) :
    (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (𝓕⁻ (F t))) ∧
    ∀ n, ContinuousOn (fun y : ℝ × V => iteratedFDeriv ℝ n (𝓕⁻ (F y.1)) y.2)
      (Set.Ici 0 ×ˢ Set.univ) := by
  let L := -(innerSL ℝ (E := V))
  have hmoment (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : Integrable (fun x => ‖x‖^n * ‖F t x‖) volume := by
    obtain ⟨b, hi, h⟩ := hb t ht n
    apply hi.mono' ((continuous_norm.pow n).aestronglyMeasurable.mul (hm t ht).norm)
    filter_upwards with x
    change ‖‖x‖^n * ‖F t x‖‖ ≤ b x
    simpa only [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))] using h t ⟨ht, le_rfl⟩ x
  constructor
  · intro t ht
    rw [show 𝓕⁻ (F t) = (𝓕 (F t)) ∘ (fun x => -x) from funext (Real.fourierInv_eq_fourier_neg _)]
    exact (Real.contDiff_fourier (N := ⊤) (fun j _ => hmoment t ht j)).comp contDiff_id.neg
  intro n
  let D (t : ℝ) (x : V) := VectorFourier.fourierPowSMulRight L (F t) x n
  have hd (t : ℝ) (ht : 0 ≤ t) : iteratedFDeriv ℝ n (𝓕⁻ (F t)) = 𝓕⁻ (D t) :=
    VectorFourier.iteratedFDeriv_fourierIntegral L (N := (n : ℕ∞)) (fun j _ => hmoment t ht j) (hm t ht) le_rfl
  suffices hh : ContinuousOn (fun y : ℝ × V => 𝓕⁻ (D y.1) y.2) (Set.Ici 0 ×ˢ Set.univ) from
    hh.congr fun y hy => congrFun (hd y.1 hy.1) y.2
  let phase (w x : V) := Complex.exp (((2 * Real.pi * inner ℝ x w : ℝ) : ℂ) * Complex.I)
  have hphase (w : V) : Continuous (phase w) := by unfold phase; fun_prop
  intro y hy
  let S : Set (ℝ × V) := Set.Ici 0 ×ˢ Set.univ
  let T := y.1+1
  have ht : y.1 < T := by dsimp [T]; linarith
  obtain ⟨b, hi, h⟩ := hb T (le_trans hy.1 ht.le) n
  let C := (2 * Real.pi * ‖L‖)^n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hnear : ∀ᶠ z : ℝ × V in 𝓝[S] y, z.1 ∈ Set.Icc 0 T := by
    have hu : ∀ᶠ z : ℝ × V in 𝓝 y, z.1 < T := continuousAt_fst.preimage_mem_nhds (Iio_mem_nhds ht)
    filter_upwards [self_mem_nhdsWithin, hu.filter_mono nhdsWithin_le_nhds] with z hz hz'
    exact ⟨hz.1, hz'.le⟩
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure V))
    (F := fun (z : ℝ × V) x => phase z.2 x • D z.1 x)
    (f := fun x => phase y.2 x • D y.1 x) (fun x => C * b x)
    (hnear.mono fun z hz => (hphase z.2).aestronglyMeasurable.smul ((hm z.1 hz.1).fourierPowSMulRight L n))
    (hnear.mono fun z hz => Eventually.of_forall fun x => by
      rw [norm_smul, show ‖phase z.2 x‖ = 1 by simp [phase, Complex.norm_exp], one_mul]
      exact (VectorFourier.norm_fourierPowSMulRight_le L (F z.1) x n).trans
        ((le_of_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left (h z.1 hz x) hC)))
    (hi.const_mul C) (Eventually.of_forall fun x => by
      have hp : Continuous (fun z : ℝ × V => phase z.2 x) := by unfold phase; fun_prop
      have hDx : ContinuousOn (fun t => D t x) (Set.Ici 0) := by
        dsimp only [D]
        simp_rw [VectorFourier.fourierPowSMulRight_eq_comp]
        apply ContinuousOn.fun_const_smul
        exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin n => V) E _).continuous.comp_continuousOn (hc x)
      exact (hp.continuousAt.continuousWithinAt (s := S)).smul
        ((hDx y.1 hy.1).comp continuous_fst.continuousWithinAt (fun (z : ℝ × V) (hz : z ∈ S) => hz.1)))
  simpa only [ContinuousWithinAt, Real.fourierInv_eq', phase, S] using hlim

/-- A bound on the forcing of a single heat mode also controls its time
derivative. Multiplication by the heat rate cancels the time integral of
the heat kernel, including the zero-rate mode. -/
theorem heat_mode_derivative_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u F : ℝ → E} {t q M : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hu : ContinuousOn u (Set.Icc 0 t)) (hf : ContinuousOn F (Set.Icc 0 t))
    (hode : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u (F s - q • u s) s)
    (hb : ∀ s ∈ Set.Icc 0 t, ‖F s‖ ≤ M) :
    ‖F t - q • u t‖ ≤ q * ‖u 0‖ + 2*M := by
  let H (s : ℝ) := Real.exp (q*(s-t))
  have hc : Continuous H := by unfold H; fun_prop
  have hI : (∫ s in 0..t, H s * ‖F s‖) ≤ (∫ s in 0..t, H s) * M := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on ht
      ((hc.continuousOn.mul hf.norm).intervalIntegrable_of_Icc ht)
      ((hc.mul continuous_const).intervalIntegrable _ _)
    intro s hs
    exact mul_le_mul_of_nonneg_left (hb s hs) (Real.exp_pos _).le
  have hheat := heatMode_duhamel_norm_le ht hu hf hode
  have harea := heatMode_remaining_add_dissipated q 0 t
  change H 0 + q * (∫ s in 0..t, H s) = 1 at harea
  have hk : q * (∫ s in 0..t, H s) ≤ 1 := by linarith [show 0 ≤ H 0 from (Real.exp_pos _).le]
  have hdec : H 0 ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq (by linarith))
  have ham : ‖u t‖ ≤ ‖u 0‖ + (∫ s in 0..t, H s) * M :=
    hheat.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hdec) hI)
  calc
    _ ≤ ‖F t‖ + ‖q • u t‖ := norm_sub_le _ _
    _ ≤ M + q * (‖u 0‖ + (∫ s in 0..t, H s) * M) := by
      rw [norm_smul, Real.norm_of_nonneg hq]
      exact add_le_add (hb t ⟨ht, le_rfl⟩) (mul_le_mul_of_nonneg_left ham hq)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hk hM]

/-- An integrable bound uniform in time permits differentiation of the
inverse Fourier integral at each physical point. -/
theorem hasDerivAt_inverse_fourier_of_dominated_modes {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {u D : ℝ → V → E} {t : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 t)
    (hu : ∀ s ∈ S, Integrable (u s) volume) (hD : ∀ s ∈ S, AEStronglyMeasurable (D s) volume)
    (hcD : ∀ x, ContinuousAt (fun s => D s x) t)
    {b : V → ℝ} (hb : Integrable b volume) (hbound : ∀ x s, s ∈ S → ‖D s x‖ ≤ b x)
    (hode : ∀ x s, s ∈ S → HasDerivAt (fun r => u r x) (D s x) s) (p : V) :
    HasDerivAt (fun s => 𝓕⁻ (u s) p) (𝓕⁻ (D t) p) t ∧
      ContinuousAt (fun y : ℝ × V => 𝓕⁻ (D y.1) y.2) (t,p) := by
  let phase (w x : V) := Complex.exp (((2 * Real.pi * inner ℝ x w : ℝ) : ℂ) * Complex.I)
  let c := phase p
  have hphase (w : V) : Continuous (phase w) := by unfold phase; fun_prop
  have hc := hphase p
  have hn (x : V) : ‖c x‖ = 1 := by simp [c, phase, Complex.norm_exp]
  have hi (s : ℝ) (hs : s ∈ S) : Integrable (fun x => c x • u s x) volume := by
    refine (hu s hs).norm.mono' (hc.aestronglyMeasurable.smul (hu s hs).aestronglyMeasurable) ?_
    filter_upwards with x
    simp only [norm_smul, hn, one_mul, le_refl]
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure V))
    (F := fun s x => c x • u s x) (F' := fun s x => c x • D s x) hS
    ((show ∀ᶠ s in 𝓝 t, s ∈ S from hS).mono fun s hs => (hi s hs).aestronglyMeasurable) (hi t (mem_of_mem_nhds hS))
    (hc.aestronglyMeasurable.smul (hD t (mem_of_mem_nhds hS)))
    (Eventually.of_forall fun x s hs => by simpa only [norm_smul, hn, one_mul] using hbound x s hs)
    hb (Eventually.of_forall fun x s hs => (hode x s hs).const_smul (c x))
  refine ⟨by simpa only [Real.fourierInv_eq', c, phase] using hh.2, ?_⟩
  have hnear : ∀ᶠ y : ℝ × V in 𝓝 (t,p), y.1 ∈ S :=
    continuousAt_fst.preimage_mem_nhds hS
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure V))
    (F := fun (y : ℝ × V) x => phase y.2 x • D y.1 x)
    (f := fun x => phase p x • D t x) b
    (hnear.mono fun y hy => (hphase y.2).aestronglyMeasurable.smul (hD y.1 hy))
    (hnear.mono fun y hy => Eventually.of_forall fun x => by
      simpa only [norm_smul, show ‖phase y.2 x‖ = 1 by simp [phase, Complex.norm_exp], one_mul] using hbound x y.1 hy)
    hb (Eventually.of_forall fun x => by
      have hcp : Continuous (fun y : ℝ × V => phase y.2 x) := by dsimp [phase]; fun_prop
      have hdx : Tendsto (fun y : ℝ × V => D y.1 x) (𝓝 (t,p)) (𝓝 (D t x)) :=
        (hcD x).tendsto.comp (continuous_fst.tendsto (t,p))
      exact (hcp.tendsto (t,p)).smul hdx)
  simpa only [ContinuousAt, Real.fourierInv_eq', phase] using hlim

open scoped FourierTransform Laplacian in
/-- The trace of the second derivative of an inverse Fourier integral is the
inverse transform of the negative squared-frequency multiplier. -/
theorem laplacian_inverse_fourier {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : V → E} (hf : AEStronglyMeasurable f volume)
    (hm : ∀ j : ℕ, j ≤ 2 → Integrable (fun x => ‖x‖^j * ‖f x‖) volume) :
    Δ (𝓕⁻ f) = 𝓕⁻ (fun x => (-((2 * Real.pi)^2 * ‖x‖^2)) • f x) := by
  classical
  let L := -(innerSL ℝ (E := V))
  let b := stdOrthonormalBasis ℝ V
  let A (x : V) := VectorFourier.fourierPowSMulRight L f x 2
  have hA : Integrable A volume := VectorFourier.integrable_fourierPowSMulRight L (hm 2 le_rfl) hf
  have hdiff : iteratedFDeriv ℝ 2 (𝓕⁻ f) = 𝓕⁻ A :=
    VectorFourier.iteratedFDeriv_fourierIntegral L (N := (2 : ℕ∞))
      (fun j hj => hm j (by exact_mod_cast hj)) hf le_rfl
  have htrace (x : V) : (∑ i, A x ![b i,b i]) = (-((2*Real.pi)^2 * ‖x‖^2)) • f x := by
    have hsum : ∑ i, (inner ℝ x (b i))^2 = ‖x‖^2 := by
      simpa only [sq, real_inner_comm (b _) x, real_inner_self_eq_norm_mul_norm] using b.sum_inner_mul_inner x x
    have hc : (-(2 * (Real.pi : ℂ) * Complex.I))^2 = ((-((2*Real.pi)^2) : ℝ) : ℂ) := by
      push_cast
      linear_combination (2 * (Real.pi : ℂ))^2 * Complex.I_sq
    simp only [A, VectorFourier.fourierPowSMulRight_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, L, neg_apply, ← sq,
      hc, ← Finset.smul_sum, ← Finset.sum_smul]
    change ((-((2*Real.pi)^2) : ℝ) : ℂ) • (∑ i, (-(inner ℝ x (b i)))^2) • f x = _
    simp only [neg_sq, hsum]
    rw [Complex.coe_smul, smul_smul, neg_mul]
  funext p
  let c (x : V) := Complex.exp (((2 * Real.pi * inner ℝ x p : ℝ) : ℂ) * Complex.I)
  have hc : Continuous c := by unfold c; fun_prop
  have hn (x : V) : ‖c x‖ = 1 := by simp [c, Complex.norm_exp]
  have hi : Integrable (fun x => c x • A x) volume := by
    refine hA.norm.mono' (hc.aestronglyMeasurable.smul hA.aestronglyMeasurable) ?_
    filter_upwards with x
    simp only [norm_smul, hn, one_mul, le_refl]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, hdiff]
  change ∑ i, (𝓕⁻ A p) ![b i,b i] = _
  simp only [Real.fourierInv_eq']
  change ∑ i, (∫ x, c x • A x) ![b i,b i] = _
  simp_rw [ContinuousMultilinearMap.integral_apply hi]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with x
    change ∑ i, (c x • A x) ![b i,b i] = c x • _
    simp only [smul_apply, ← Finset.smul_sum, htrace]
  · intro i _
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => V) E ![b i,b i]).integrable_comp hi)

open scoped Laplacian in
/-- In a projected evolution equation, the negative radial multiplier
contributes the physical Laplacian with coefficient equal to the viscosity. -/
theorem inverse_projected_diffusion_eq_laplacian {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f F : V → E} (hf : AEStronglyMeasurable f volume)
    (hm : ∀ j : ℕ, j ≤ 2 → Integrable (fun x => ‖x‖^j * ‖f x‖) volume)
    (hF : Integrable F volume) (ν : ℝ) (p : V) :
    𝓕⁻ (fun x => F x - ((ν*(2*Real.pi)^2)*‖x‖^2) • f x) p =
      𝓕⁻ F p + ν • (Δ (𝓕⁻ f)) p := by
  let c (x : V) := Complex.exp (((2 * Real.pi * inner ℝ x p : ℝ) : ℂ) * Complex.I)
  have hc : Continuous c := by unfold c; fun_prop
  have hn (x : V) : ‖c x‖ = 1 := by simp [c, Complex.norm_exp]
  have hi : Integrable (fun x => c x • F x) volume := by
    refine hF.norm.mono' (hc.aestronglyMeasurable.smul hF.aestronglyMeasurable) ?_
    filter_upwards with x
    simp only [norm_smul, hn, one_mul, le_refl]
  let g (x : V) := (-((2 * Real.pi)^2 * ‖x‖^2)) • f x
  have hg : Integrable (fun x => c x • g x) volume := by
    apply ((hm 2 le_rfl).const_mul ((2*Real.pi)^2)).mono'
      (hc.aestronglyMeasurable.smul ((show Measurable (fun x : V => -((2*Real.pi)^2 * ‖x‖^2)) by fun_prop).aestronglyMeasurable.smul hf))
    filter_upwards with x
    change ‖c x • g x‖ ≤ (2*Real.pi)^2 * (‖x‖^2 * ‖f x‖)
    simp only [g, norm_smul, hn, one_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (2*Real.pi)^2 * ‖x‖^2), mul_assoc, le_refl]
  rw [laplacian_inverse_fourier hf hm]
  simp only [Real.fourierInv_eq']
  change _ = (∫ x, c x • F x) + ν • ∫ x, c x • g x
  have hiν : Integrable (fun x => ν • c x • g x) volume := hg.smul ν
  rw [← integral_smul, ← integral_add hi hiν]
  apply integral_congr_ae
  filter_upwards with x
  change c x • (F x - _ • f x) = c x • F x + ν • c x • g x
  dsimp only [g]
  rw [smul_sub, smul_comm ν, ← smul_add, smul_smul, mul_neg, neg_smul, sub_eq_add_neg, mul_assoc]
  rw [smul_add, smul_neg]

/-- A directional derivative in physical space multiplies the inverse
Fourier integrand by the signed coordinate and the factor 2πi. -/
theorem directional_inverse_fourier {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : V → E} (hf : Integrable f volume)
    (h₁ : Integrable (fun x => ‖x‖ * ‖f x‖) volume) (p e : V) :
    fderiv ℝ (𝓕⁻ f) p e =
      𝓕⁻ (fun x => (2 * (Real.pi : ℂ) * Complex.I) • (inner ℝ x e) • f x) p := by
  let L := -(innerSL ℝ (E := V))
  let A := VectorFourier.fourierSMulRight L f
  have hd : fderiv ℝ (𝓕⁻ f) = 𝓕⁻ A := VectorFourier.fderiv_fourierIntegral L hf h₁
  have hA : Integrable A volume := by
    refine (h₁.const_mul (2*Real.pi*‖L‖)).mono' (hf.aestronglyMeasurable.fourierSMulRight) ?_
    filter_upwards with x
    simpa only [mul_assoc] using VectorFourier.norm_fourierSMulRight_le L f x
  rw [hd, Real.fourierInv_eq, Real.fourierInv_eq]
  have hi := (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
    (by apply L.continuous₂ : Continuous (fun q : V × V => L.toLinearMap₁₂ q.1 q.2)) p).2 hA
  change Integrable (fun x => Real.fourierChar (-(-(inner ℝ x p))) • A x) volume at hi
  simp only [neg_neg] at hi
  rw [ContinuousLinearMap.integral_apply hi]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Circle.smul_def, smul_apply, A, VectorFourier.fourierSMulRight_apply]
  change _ • (-(2 * (Real.pi : ℂ) * Complex.I)) • (-(inner ℝ x e)) • f x = _
  simp only [neg_smul, smul_neg, neg_neg]

open scoped Convolution in
/-- The first absolute moment of a bilinear convolution is finite if both
inputs have finite mass and first absolute moment. -/
theorem integrable_first_moment_convolution {𝕜 V E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G]
    (B : E →L[𝕜] F →L[𝕜] G) {f : V → E} {g : V → F} (hf : Integrable f volume)
    (hg : Integrable g volume) (hf₁ : Integrable (fun x => ‖x‖ * ‖f x‖) volume)
    (hg₁ : Integrable (fun x => ‖x‖ * ‖g x‖) volume) :
    Integrable (fun x => ‖x‖ * ‖(f ⋆[B] g) x‖) volume := by
  let mul := ContinuousLinearMap.mul ℝ ℝ
  have hleft := hf₁.convolution_integrand mul hg.norm
  have hright := hf.norm.convolution_integrand mul hg₁
  have hp : Integrable (fun z : V × V => ‖z.1‖ • B (f z.2) (g (z.1-z.2))) (volume.prod volume) := by
    refine ((hleft.add hright).const_mul ‖B‖).mono'
      (continuous_fst.norm.aestronglyMeasurable.smul (hf.aestronglyMeasurable.convolution_integrand B hg.aestronglyMeasurable)) ?_
    filter_upwards with z
    change ‖‖z.1‖ • B (f z.2) (g (z.1-z.2))‖ ≤ ‖B‖ *
      (‖z.2‖ * ‖f z.2‖ * ‖g (z.1-z.2)‖ + ‖f z.2‖ * (‖z.1-z.2‖ * ‖g (z.1-z.2)‖))
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    have htri := norm_add_le (z.1-z.2) z.2
    rw [sub_add_cancel] at htri
    calc
      _ ≤ (‖z.1-z.2‖ + ‖z.2‖) * (‖B‖ * ‖f z.2‖ * ‖g (z.1-z.2)‖) :=
        mul_le_mul htri (B.le_opNorm₂ _ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  simpa only [integral_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _), MeasureTheory.convolution] using hp.integral_prod_left.norm

open scoped Convolution in
/-- Inverting a differentiated Fourier convolution gives the directional
derivative of the pointwise bilinear product of the two physical fields. -/
theorem directional_product_inverse_convolution {V E F G : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (B : E →L[ℂ] F →L[ℂ] G) {f : V → E} {g : V → F} (hf : Integrable f volume)
    (hg : Integrable g volume) (hf₁ : Integrable (fun x => ‖x‖ * ‖f x‖) volume)
    (hg₁ : Integrable (fun x => ‖x‖ * ‖g x‖) volume) (p e : V) :
    fderiv ℝ (fun y => B (𝓕⁻ f y) (𝓕⁻ g y)) p e =
      𝓕⁻ (fun x => (2 * (Real.pi : ℂ) * Complex.I) • (inner ℝ x e) • (f ⋆[B] g) x) p := by
  have hprod : 𝓕⁻ (f ⋆[B] g) = (fun y => B (𝓕⁻ f y) (𝓕⁻ g y)) := by
    funext y
    simpa only [Real.fourierInv_eq_fourier_neg] using Real.fourier_bilin_convolution_eq B hf hg (-y)
  rw [← hprod]
  exact directional_inverse_fourier (hf.integrable_convolution B hg) (integrable_first_moment_convolution B hf hg hf₁ hg₁) p e

open scoped Convolution in
/-- For a frequency vector expanded in physical coordinate directions,
the inverse Fourier tensor divergence is the divergence of the physical
flux, with the positive derivative symbol 2πi. -/
theorem inverse_fourier_divergence_eq_flux_derivatives {ι V E : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : ι → V) (b : ι → E) {frequency : V → E}
    (hexp : ∀ x, frequency x = ∑ i, inner ℝ x (e i) • b i)
    {f g : V → E} (hf : Integrable f volume) (hg : Integrable g volume)
    (hf₁ : Integrable (fun x => ‖x‖ * ‖f x‖) volume) (hg₁ : Integrable (fun x => ‖x‖ * ‖g x‖) volume)
    (p : V) :
    𝓕⁻ (fun x => (2 * (Real.pi : ℂ) * Complex.I) • euclideanFourierDivergence volume frequency f g x) p =
      ∑ i, fderiv ℝ (fun y => (inner ℂ (b i) (𝓕⁻ f y)) • 𝓕⁻ g y) p (e i) := by
  classical
  let B (i : ι) : E →L[ℂ] E →L[ℂ] E := (ContinuousLinearMap.lsmul ℂ ℂ).comp (innerSL ℂ (b i))
  let flux (i : ι) := f ⋆[B i] g
  let d : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let G (i : ι) (x : V) := d • (inner ℝ x (e i)) • flux i x
  have he (i : ι) : fderiv ℝ (fun y => (inner ℂ (b i) (𝓕⁻ f y)) • 𝓕⁻ g y) p (e i) = 𝓕⁻ (G i) p :=
    directional_product_inverse_convolution (B i) hf hg hf₁ hg₁ p (e i)
  have hsum : (fun x => d • euclideanFourierDivergence volume frequency f g x) =ᵐ[volume]
      (fun x => ∑ i, G i x) := by
    filter_upwards [ae_all_iff.mpr (fun i => hf.ae_convolution_exists (B i) hg)] with x hx
    dsimp only [G, euclideanFourierDivergence]
    rw [← Finset.smul_sum]
    congr 1
    have hi (i : ι) : Integrable (fun y => inner ℝ x (e i) • B i (f y) (g (x-y))) volume :=
      (hx i).integrable.smul _
    simp only [flux, MeasureTheory.convolution, ← integral_smul]
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    apply integral_congr_ae
    filter_upwards with y
    rw [hexp, sum_inner, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℂ ((inner ℝ x (e i)) • b i) (f y) • g (x-y) =
      inner ℝ x (e i) • (inner ℂ (b i) (f y) • g (x-y))
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, ← Complex.coe_smul, smul_smul]
  let c (x : V) := Complex.exp (((2 * Real.pi * inner ℝ x p : ℝ) : ℂ) * Complex.I)
  have hc : Continuous c := by unfold c; fun_prop
  have hn (x : V) : ‖c x‖ = 1 := by simp [c, Complex.norm_exp]
  have hi (i : ι) : Integrable (fun x => c x • G i x) volume := by
    have hfl := hf.integrable_convolution (B i) hg
    have hm := integrable_first_moment_convolution (B i) hf hg hf₁ hg₁
    have hmeas : AEStronglyMeasurable (fun x => inner ℝ x (e i) • flux i x) volume :=
      (show Continuous (fun x : V => inner ℝ x (e i)) by fun_prop).aestronglyMeasurable.smul hfl.aestronglyMeasurable
    refine (hm.const_mul (‖d‖ * ‖e i‖)).mono' (hc.aestronglyMeasurable.smul (hmeas.const_smul d)) ?_
    filter_upwards with x
    change ‖c x • d • inner ℝ x (e i) • flux i x‖ ≤ (‖d‖ * ‖e i‖) * (‖x‖ * ‖flux i x‖)
    simp only [norm_smul, hn, one_mul]
    calc
      _ ≤ ‖d‖ * ((‖x‖ * ‖e i‖) * ‖flux i x‖) := by
        gcongr; exact norm_inner_le_norm _ _
      _ = _ := by ring
  change 𝓕⁻ (fun x => d • euclideanFourierDivergence volume frequency f g x) p = _
  rw [Real.fourierInv_congr_ae hsum p]
  simp_rw [he]
  simp only [Real.fourierInv_eq', Finset.smul_sum]
  exact integral_finsetSum _ (fun i _ => hi i)

/-- Embed a real Euclidean frequency coordinatewise into the complex
velocity space used by the Fourier evolution. -/
noncomputable def complexFrequency {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun i => (x i : ℂ))

theorem complexFrequency_coordinates {d : ℕ} :
    Measurable (@complexFrequency d) ∧ (∀ x : EuclideanSpace ℝ (Fin d), ‖complexFrequency x‖ = ‖x‖) ∧
      ∀ x, complexFrequency x = ∑ i, inner ℝ x (EuclideanSpace.basisFun (Fin d) ℝ i) •
        EuclideanSpace.basisFun (Fin d) ℂ i := by
  refine ⟨?_, ?_, ?_⟩
  · have hc : Continuous (@complexFrequency d) := by unfold complexFrequency; fun_prop
    exact hc.measurable
  · intro x
    simp only [EuclideanSpace.norm_eq, complexFrequency, Complex.norm_real]
  · intro x
    have h := (EuclideanSpace.basisFun (Fin d) ℂ).sum_repr (complexFrequency x)
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.inner_basisFun_real, complexFrequency,
      WithLp.ofLp_toLp, Complex.coe_smul] using h.symm

/-- Differentiate a global projected Fourier solution in physical space. The
compact-time bound on its weighted norm controls the nonlinear convolution,
and the heat equation controls the Laplacian term with the same majorant. -/
theorem hasDerivAt_inverse_projected_mode_path {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {m : ℕ} (hm : Module.finrank ℝ V < m) {a : ℝ} (ha : 0 ≤ a) (σ : ℂ)
    {z : ℝ → Lp E 2 (volume : Measure V)} (hz : Continuous z)
    {u : ℝ → V → E} (hrep : ∀ t ≥ 0, u t =ᵐ[volume] fun x => (((1+‖x‖)^(m+1) : ℝ))⁻¹ • z t x)
    (g : 𝓢(V,E)) (hzero : u 0 = g)
    (hode : ∀ t ≥ 0, ∀ x, HasDerivAt (fun s => u s x)
      (σ • euclideanLeray (frequency x) (euclideanFourierDivergence volume frequency (u t) (u t) x) -
        (a*‖x‖^2) • u t x) t) {t : ℝ} (ht : 0 < t) (p : V) :
    HasDerivAt (fun s => 𝓕⁻ (u s) p)
      (𝓕⁻ (fun x => σ • euclideanLeray (frequency x)
        (euclideanFourierDivergence volume frequency (u t) (u t) x) - (a*‖x‖^2) • u t x) p) t ∧
    ContinuousAt (fun y : ℝ × V => 𝓕⁻ (fun x => σ • euclideanLeray (frequency x)
      (euclideanFourierDivergence volume frequency (u y.1) (u y.1) x) - (a*‖x‖^2) • u y.1 x) y.2) (t,p) ∧
    Integrable (fun x => σ • euclideanLeray (frequency x)
      (euclideanFourierDivergence volume frequency (u t) (u t) x)) volume := by
  let T := t+1
  let b (x : V) := (((1+‖x‖)^(m+1) : ℝ))⁻¹
  let f (s : ℝ) (x : V) := b x • z s x
  let F (s : ℝ) (x : V) := σ • euclideanLeray (frequency x)
    (euclideanFourierDivergence volume frequency (u s) (u s) x)
  let q (x : V) := a*‖x‖^2
  have hq (x : V) : 0 ≤ q x := by dsimp [q]; positivity
  have hT : t < T := by dsimp [T]; linarith
  obtain ⟨B, hB⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := T)).exists_bound_of_continuousOn hz.continuousOn
  let C := ‖σ‖ * (B*B)
  let M (x : V) := C * (((1+‖x‖)^m : ℝ))⁻¹
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (mul_self_nonneg B)
  have hM (x : V) : 0 ≤ M x := mul_nonneg hC (by positivity)
  have hMi : Integrable M volume := by
    have hh := integrable_one_add_norm (E := V) (μ := (volume : Measure V))
      (r := (m : ℝ)) (by exact_mod_cast hm)
    apply (hh.const_mul C).congr
    filter_upwards with x
    change C * (1+‖x‖)^(-(m:ℝ)) = C * (((1+‖x‖)^m : ℝ))⁻¹
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hF (x : V) (s : ℝ) (hs : s ∈ Set.Icc 0 T) : ‖F s x‖ ≤ M x := by
    have hh := weighted_projected_mode_bound volume frequency (m+1) (z s) (z s)
      (hrep s hs.1) (hrep s hs.1) x
    have hw : ‖x‖ * (((1+‖x‖)^(m+1) : ℝ))⁻¹ ≤ (((1+‖x‖)^m : ℝ))⁻¹ := by
      rw [pow_succ, mul_inv_rev, ← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) ((mul_inv_le_iff₀ (by positivity : 0 < 1+‖x‖)).mpr (by linarith))
    rw [hnorm] at hh
    calc
      ‖F s x‖ = ‖σ‖ * _ := norm_smul _ _
      _ ≤ ‖σ‖ * ((((1+‖x‖)^m : ℝ))⁻¹ * (B*B)) :=
        mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul hw
          (mul_self_le_mul_self (norm_nonneg _) (hB s hs)) (by positivity) (by positivity))) (norm_nonneg _)
      _ = M x := by dsimp [M, C]; ring
  have hFc (x : V) : ContinuousOn (fun s => F s x) (Set.Ici 0) := by
    have hc := continuous_projected_mode_forcing volume frequency (m+1) hz
      (f := f) (fun _ => EventuallyEq.rfl) σ x
    apply hc.continuousOn.congr
    intro s hs
    dsimp only [F]
    rw [euclideanFourierDivergence_congr volume frequency (hrep s hs) (hrep s hs)]
  have hFm (s : ℝ) (hs : 0 ≤ s) : Measurable (F s) := by
    have hfm : Measurable (f s) := (show Measurable b by dsimp [b]; fun_prop).smul (Lp.stronglyMeasurable (z s)).measurable
    have hd := measurable_euclideanFourierDivergence_path (X := ℝ) volume hfreq
      (hfm.comp measurable_snd) (hfm.comp measurable_snd)
    have hslice := hd.comp ((measurable_const (a := s)).prodMk (measurable_id (α := V)))
    unfold F
    rw [euclideanFourierDivergence_congr volume frequency (hrep s hs) (hrep s hs)]
    exact measurable_const.smul (measurable_euclideanLeray hfreq hslice)
  have hi (s : ℝ) (hs : 0 ≤ s) : Integrable (u s) volume := by
    obtain ⟨L, _, hL⟩ := exists_lipschitz_L2_to_L1_multiplier (E := E)
      (memLp_polynomialWeight_inv (V := V) (m := m+1) (by omega))
    exact (L1.integrable_coeFn (L (z s))).congr ((hL (z s)).trans (hrep s hs).symm)
  have hD (x : V) (s : ℝ) (hs : s ∈ Set.Ioo 0 T) :
      ‖F s x - q x • u s x‖ ≤ q x * ‖g x‖ + 2*M x := by
    rw [← hzero]
    exact heat_mode_derivative_norm_le hs.1.le (hq x) (hM x)
      (fun r hr => (hode r hr.1 x).continuousAt.continuousWithinAt)
      ((hFc x).mono fun _ hr => hr.1)
      (fun r hr => hode r hr.1.le x) (fun r hr => hF x r ⟨hr.1, hr.2.trans hs.2.le⟩)
  have hFi : Integrable (F t) volume := hMi.mono' (hFm t ht.le).aestronglyMeasurable
    (Eventually.of_forall fun x => hF x t ⟨ht.le, hT.le⟩)
  suffices hh : HasDerivAt (fun s => 𝓕⁻ (u s) p) (𝓕⁻ (fun x => F t x - q x • u t x) p) t ∧
      ContinuousAt (fun y : ℝ × V => 𝓕⁻ (fun x => F y.1 x - q x • u y.1 x) y.2) (t,p)
    from ⟨hh.1, hh.2, hFi⟩
  apply hasDerivAt_inverse_fourier_of_dominated_modes (D := fun s x => F s x - q x • u s x)
    (Ioo_mem_nhds ht hT) (fun s hs => hi s hs.1.le)
    (fun s hs => (hFm s hs.1.le).aestronglyMeasurable.sub ((show Measurable q by dsimp [q]; fun_prop).aestronglyMeasurable.smul
      (hi s hs.1.le).aestronglyMeasurable))
    (fun x => ((hFc x).continuousAt (Ici_mem_nhds ht)).sub
      (continuousAt_const.smul (hode t ht.le x).continuousAt))
    (b := fun x => q x * ‖g x‖ + 2*M x) _ hD (fun x s hs => hode s hs.1.le x) p
  simpa only [q, mul_assoc, Pi.add_def] using ((g.integrable_pow_mul volume 2).const_mul a).add (hMi.const_mul 2)

/-- Coordinatewise complex conjugation on the velocity space. -/
noncomputable def velocityConjugation (d : ℕ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) where
  toFun z := WithLp.toLp 2 (fun i => conj (z i))
  invFun z := WithLp.toLp 2 (fun i => conj (z i))
  left_inv z := by ext i; simp
  right_inv z := by ext i; simp
  map_add' z v := by ext i; simp
  map_smul' r z := by ext i; simp [Complex.real_smul]
  norm_map' z := by simp [EuclideanSpace.norm_eq]

theorem velocityConjugation_smul {d : ℕ} (a : ℂ) (z : EuclideanSpace ℂ (Fin d)) :
    velocityConjugation d (a • z) = conj a • velocityConjugation d z := by
  ext i
  exact map_mul conj a (z i)

theorem velocityConjugation_inner {d : ℕ} (z v : EuclideanSpace ℂ (Fin d)) :
    inner ℂ (velocityConjugation d z) (velocityConjugation d v) = conj (inner ℂ z v) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, velocityConjugation]

theorem velocityConjugation_frequency {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    velocityConjugation d (complexFrequency (-x)) = -complexFrequency x := by
  ext i
  simp [velocityConjugation, complexFrequency]

/-- Reflection of frequency followed by conjugation reverses the sign
of the tensor divergence before multiplication by the imaginary symbol. -/
theorem conjugate_reflect_fourier_divergence {V E : Type*}
    [NormedAddCommGroup V] [MeasurableSpace V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (μ : Measure V) [μ.IsNegInvariant]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ (c : ℂ) (v : E), J (c • v) = conj c • J v)
    (hinner : ∀ y z : E, inner ℂ (J y) (J z) = conj (inner ℂ y z))
    (frequency : V → E) (hfreq : ∀ x, J (frequency (-x)) = -frequency x) (f g : V → E) (x : V) :
    J (euclideanFourierDivergence μ frequency f g (-x)) =
      -euclideanFourierDivergence μ frequency (fun y => J (f (-y))) (fun y => J (g (-y))) x := by
  unfold euclideanFourierDivergence
  change J.toContinuousLinearEquiv (∫ y, inner ℂ (frequency (-x)) (f y) • g (-x-y) ∂μ) = _
  rw [← J.toContinuousLinearEquiv.integral_comp_comm, ← integral_neg]
  rw [← integral_neg_eq_self (fun y => J.toContinuousLinearEquiv (inner ℂ (frequency (-x)) (f y) • g (-x-y))) μ]
  apply integral_congr_ae
  filter_upwards with y
  change J (_ • g (-x - -y)) = -(_ • J (g (-(x-y))))
  rw [hJ, ← hinner, hfreq, inner_neg_left, neg_smul, neg_sub_neg]
  rw [neg_sub]

theorem conjugate_reflect_leray {V E : Type*} [Neg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ (c : ℂ) (v : E), J (c • v) = conj c • J v)
    (hinner : ∀ y z : E, inner ℂ (J y) (J z) = conj (inner ℂ y z))
    (frequency : V → E) (hfreq : ∀ x, J (frequency (-x)) = -frequency x) (v : E) (x : V) :
    J (euclideanLeray (frequency (-x)) v) = euclideanLeray (frequency x) (J v) := by
  have hn := J.norm_map (frequency (-x))
  rw [hfreq, norm_neg] at hn
  simp only [euclideanLeray, map_sub, hJ, map_div₀, ← hinner, hfreq, inner_neg_left,
    Complex.conj_ofReal, ← hn, neg_div, neg_smul, smul_neg, neg_neg]

/-- A real-linear conjugation composed with frequency reflection acts
continuously on the Fourier restart space. -/
noncomputable def reflectConjugateL2 {V E : Type*} [MeasurableSpace V] [Neg V] [MeasurableNeg V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure V) [μ.IsNegInvariant]
    (J : E ≃ₗᵢ[ℝ] E) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  (J.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ).comp
    (Lp.compMeasurePreservingₗᵢ ℝ Neg.neg μ.measurePreserving_neg).toContinuousLinearMap

theorem reflectConjugateL2_ae {V E : Type*} [MeasurableSpace V] [Neg V] [MeasurableNeg V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure V) [μ.IsNegInvariant]
    (J : E ≃ₗᵢ[ℝ] E) (U : Lp E 2 μ) :
    (reflectConjugateL2 μ J U : V → E) =ᵐ[μ] fun x => J (U (-x)) := by
  let R := Lp.compMeasurePreserving Neg.neg μ.measurePreserving_neg U
  have h := J.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL (p := 2) R
  filter_upwards [h, Lp.coeFn_compMeasurePreserving U μ.measurePreserving_neg] with x hx hy
  exact hx.trans (congrArg J hy)

theorem conjugate_fourier_reflect {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ (c : ℂ) (v : E), J (c • v) = conj c • J v)
    (f : V → E) (p : V) :
    J (𝓕 f (-p)) = 𝓕 (fun x => J (f x)) p := by
  simp only [Real.fourier_eq']
  change J.toContinuousLinearEquiv (∫ x, Complex.exp (((-2 * Real.pi * inner ℝ x (-p) : ℝ) : ℂ) * Complex.I) • f x) = _
  rw [← J.toContinuousLinearEquiv.integral_comp_comm]
  apply integral_congr_ae
  filter_upwards with x
  change J (_ • f x) = _ • J (f x)
  rw [hJ, ← Complex.exp_conj]
  simp [inner_neg_right, mul_neg, map_ofNat]

theorem conjugate_inverse_fourier {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ (c : ℂ) (v : E), J (c • v) = conj c • J v)
    (f : V → E) (p : V) :
    J (𝓕⁻ f p) = 𝓕⁻ (fun x => J (f (-x))) p := by
  rw [Real.fourierInv_eq_fourier_neg, conjugate_fourier_reflect J hJ, Real.fourierInv_eq_fourier_comp_neg]
  simp

/-- Reflection-conjugation commutes with the weighted positive-time kernel.
The sign from the divergence cancels conjugation of the imaginary coefficient. -/
theorem reflectConjugateL2_kernel {V E : Type*}
    [NormedAddCommGroup V] [MeasurableSpace V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ : Measure V) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ (c : ℂ) (v : E), J (c • v) = conj c • J v)
    (hinner : ∀ y z : E, inner ℂ (J y) (J z) = conj (inner ℂ y z))
    (frequency : V → E) (hfreq : ∀ x, J (frequency (-x)) = -frequency x)
    (σ : ℂ) (hσ : conj σ = -σ) (a : ℝ) (m : ℕ) :
    let H := Lp E 2 μ
    let w (x : V) := (1+‖x‖)^m
    let f (z : H) (x : V) := (w x)⁻¹ • z x
    let L := reflectConjugateL2 μ J
    ∀ K : ℝ → H →L[ℝ] H →L[ℝ] H,
      (∀ t > 0, ∀ Y Z : H, (K t Y Z : V → E) =ᵐ[μ] fun x =>
        σ • (Real.exp (-(a*t*‖x‖^2)) • euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence μ frequency (f Y) (f Z) x))) →
      ∀ t > 0, ∀ Y Z, L (K t Y Z) = K t (L Y) (L Z) := by
  intro H w f L K hk t ht Y Z
  have he (U : H) : f (L U) =ᵐ[μ] fun x => J (f U (-x)) := by
    filter_upwards [reflectConjugateL2_ae μ J U] with x hx
    dsimp only [f, w]
    rw [norm_neg, map_smul, ← hx]
  have hD := euclideanFourierDivergence_congr μ frequency (he Y) (he Z)
  have hneg (ξ u : E) : euclideanLeray ξ (-u) = -euclideanLeray ξ u := by
    simp only [euclideanLeray_eq_starProjection, map_neg]
  apply Lp.ext
  filter_upwards [reflectConjugateL2_ae μ J (K t Y Z),
    μ.measurePreserving_neg.quasiMeasurePreserving.ae_eq_comp (hk t ht Y Z),
    hk t ht (L Y) (L Z)] with x hx hK hK'
  rw [hx, hK', hD]
  change (K t Y Z) (-x) = _ at hK
  rw [hK, Function.comp_apply]
  rw [hJ, hσ, map_smul, conjugate_reflect_leray J hJ hinner frequency hfreq, map_smul,
    conjugate_reflect_fourier_divergence μ J hJ hinner frequency hfreq, norm_neg]
  simp only [w, norm_neg, smul_neg, hneg, neg_smul, neg_neg]

theorem reflectConjugateL2_heat {V E : Type*}
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure V) [μ.IsNegInvariant]
    (J : E ≃ₗᵢ[ℝ] E) (s : ℝ) (U : Lp E 2 μ) :
    reflectConjugateL2 μ J (heatL2 s U) = heatL2 s (reflectConjugateL2 μ J U) := by
  apply Lp.ext
  filter_upwards [reflectConjugateL2_ae μ J (heatL2 s U),
    μ.measurePreserving_neg.quasiMeasurePreserving.ae_eq_comp (heatL2_ae_eq s U),
    heatL2_ae_eq s (reflectConjugateL2 μ J U), reflectConjugateL2_ae μ J U] with x hx h h' hu
  change (heatL2 s U) (-x) = _ at h
  rw [hx, h, h', hu]
  change J (Real.exp _ • U (-x)) = Real.exp _ • J (U (-x))
  rw [map_smul, norm_neg]

/-- A global mild solution carries the Hermitian symmetry of its initial
Fourier transform. Equality of the reflected and original weighted paths
follows from mild uniqueness. -/
theorem global_mild_hermitian_symmetry {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ (c : ℂ) (v : E), J (c • v) = conj c • J v)
    (hinner : ∀ y z : E, inner ℂ (J y) (J z) = conj (inner ℂ y z))
    (frequency : V → E) (hfreq : ∀ x, J (frequency (-x)) = -frequency x)
    {σ : ℂ} (hσ : conj σ = -σ) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (m : ℕ) :
    let H := Lp E 2 (volume : Measure V)
    let w (x : V) := (1+‖x‖)^m
    let f (z : H) (x : V) := (w x)⁻¹ • z x
    ∀ (K : ℝ → H →L[ℝ] H →L[ℝ] H) (i : H) (z : ℝ → H) (g : 𝓢(V,E))
      (u : ℝ → V → E), ContinuousOn K (Set.Ioi 0) →
      (∀ s > 0, ∀ Y Z : H, ‖K s Y Z‖ ≤ C * ‖Y‖ * ‖Z‖ * (Real.sqrt (a*s))⁻¹) →
      (∀ t > 0, ∀ Y Z : H, (K t Y Z : V → E) =ᵐ[volume] fun x =>
        σ • (Real.exp (-(a*t*‖x‖^2)) • euclideanLeray (frequency x)
          (w x • euclideanFourierDivergence volume frequency (f Y) (f Z) x))) →
      f i =ᵐ[volume] ((𝓕 g : 𝓢(V,E)) : V → E) → (∀ x, J (g x) = g x) →
      Continuous z → (∀ t ≥ 0, z t = heatL2 (a*t) i + ∫ s in 0..t, K (t-s) (z s) (z s)) →
      (∀ t ≥ 0, u t =ᵐ[volume] f (z t)) → ∀ t ≥ 0,
        (fun x => J (u t (-x))) =ᵐ[volume] u t := by
  intro H w f K i z g u hc hn hk hi hg hz he hu
  let L := reflectConjugateL2 (volume : Measure V) J
  let S (d : ℝ) : H →L[ℝ] H := heatL2CLM (a*d)
  have hL (U : H) : f (L U) =ᵐ[volume] fun x => J (f U (-x)) := by
    filter_upwards [reflectConjugateL2_ae volume J U] with x hx
    dsimp only [f, w]
    rw [norm_neg, map_smul, ← hx]
  have hS (d : ℝ) (hd : 0 ≤ d) (b : ℝ) (hb : 0 ≤ b) (y : H) :
      S d (S b y) = S (d+b) y := by
    change heatL2 (a*d) (heatL2 (a*b) y) = heatL2 (a*(d+b)) y
    rw [mul_add, heatL2_add_time (mul_nonneg ha.le hd) (mul_nonneg ha.le hb)]
  have hK (d : ℝ) (hd : 0 ≤ d) (b : ℝ) (hb : 0 < b) (y : H) :
      S d (K b y y) = K (d+b) y y := by
    apply heatL2_comp_of_fourierSymbol ha.le (fun t => K t y y)
      (fun x => σ • euclideanLeray (frequency x)
        (w x • euclideanFourierDivergence volume frequency (f y) (f y) x)) _ hd hb
    intro t ht
    filter_upwards [hk t ht y y] with x hx
    exact hx.trans (smul_comm _ _ _)
  have hinit : L i = i := by
    have hfi : (fun x => J (f i (-x))) =ᵐ[volume] f i := by
      filter_upwards [volume.measurePreserving_neg.quasiMeasurePreserving.ae_eq_comp hi, hi] with x hx hx'
      change f i (-x) = 𝓕 (g : V → E) (-x) at hx
      rw [hx, conjugate_fourier_reflect J hJ, show (fun y => J (g y)) = (g : V → E) from funext hg, hx']
      rfl
    apply Lp.ext
    filter_upwards [(hL i).trans hfi] with x hx
    have hw : w x ≠ 0 := by dsimp [w]; positivity
    simpa only [f, smul_smul, mul_inv_cancel₀ hw, one_smul] using congrArg (fun y : E => w x • y) hx
  have mapped := map_global_mild_path S L K K (fun t _ y => reflectConjugateL2_heat volume J (a*t) y)
    (reflectConjugateL2_kernel volume J hJ hinner frequency hfreq σ hσ a m K hk) z i
    (fun t ht => intervalIntegrable_heatDuhamel_path ha hC K hc hn z hz 0 t t le_rfl ht le_rfl) he
  rw [hinit] at mapped
  have heq := eqOn_global_mild_paths ha hC S K hc hn hS hK z (fun t => L (z t)) hz (L.continuous.comp hz) i he mapped
  intro t ht
  have hu' := volume.measurePreserving_neg.quasiMeasurePreserving.ae_eq_comp (hu t ht)
  have hl := hL (z t)
  rw [← show z t = L (z t) from heq ht] at hl
  filter_upwards [hu', hl, hu t ht] with x hx hlx hux
  change u t (-x) = f (z t) (-x) at hx
  exact (congrArg J hx).trans (hlx.symm.trans hux.symm)

/-- The physical field is the inverse integral of one spectrum. Its polynomially
weighted L² lifts are continuous, and one lift has a global time bound. -/
def HasControlledFourierSpectrum {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : ℝ → V → E) : Prop :=
  ∃ f : ℝ → V → E, (∀ t ≥ 0, Integrable (f t) volume ∧ v t = 𝓕⁻ (f t)) ∧
    (∀ n : ℕ, ∃ Z : ℝ → Lp E 2 (volume : Measure V), Continuous Z ∧ ∀ t ≥ 0,
      f t =ᵐ[volume] fun x => (((1+‖x‖)^n : ℝ))⁻¹ • Z t x) ∧
    ∃ (k : ℕ) (Z : ℝ → Lp E 2 (volume : Measure V)) (B : ℝ), ∀ t ≥ 0,
      ‖Z t‖ ^ 2 ≤ B ∧ f t =ᵐ[volume] fun x => (((1+‖x‖)^k : ℝ))⁻¹ • Z t x

open scoped Laplacian in
/-- The physical time derivative is the sum of viscous diffusion and the
inverse transform of the projected nonlinear forcing. -/
private theorem projected_evolution_with_symmetry {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(V, E)) :
    let a := ν * (2 * Real.pi) ^ 2
    let σ : ℂ := -(2 * Real.pi) * Complex.I
    let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
    1 < Module.finrank ℝ V → ‖σ‖ * A₀.toReal < a →
    ∃ (u : ℝ → V → E) (v : ℝ → V → E), u 0 = (𝓕 g : 𝓢(V,E)) ∧ v 0 = g ∧
      Continuous (fun p : ℝ × V => v p.1 p.2) ∧
      (∃ (k : ℕ) (Z : ℝ → Lp E 2 (volume : Measure V)) (B : ℝ), ∀ t ≥ 0,
        ‖Z t‖ ^ 2 ≤ B ∧ u t =ᵐ[volume] fun x => (((1+‖x‖)^k : ℝ))⁻¹ • Z t x) ∧
      (∀ n : ℕ, ∃ Z : ℝ → Lp E 2 (volume : Measure V), Continuous Z ∧ ∀ t ≥ 0,
        u t =ᵐ[volume] fun x => (((1+‖x‖)^n : ℝ))⁻¹ • Z t x) ∧
      (∀ n, ContinuousOn (fun z : ℝ × V => iteratedFDeriv ℝ n (v z.1) z.2)
        (Set.Ici 0 ×ˢ Set.univ)) ∧
      (∀ t ≥ 0, v t = 𝓕⁻ (u t) ∧ ContDiff ℝ (⊤ : ℕ∞) (v t)) ∧
      (∀ t ≥ 0, ∀ x, inner ℂ (frequency x) (u t x) =
        Real.exp (-((a*‖x‖^2)*t)) • inner ℂ (frequency x) ((𝓕 g) x)) ∧
      (∀ t > 0, ∀ p, HasDerivAt (fun s => v s p)
        (𝓕⁻ (fun x => σ • euclideanLeray (frequency x)
          (euclideanFourierDivergence volume frequency (u t) (u t) x) - (a*‖x‖^2) • u t x) p) t ∧
        ContinuousAt (fun y : ℝ × V => deriv (fun s => v s y.2) y.1) (t,p)) ∧
      (∀ t > 0, ∀ p, deriv (fun s => v s p) t =
        𝓕⁻ (fun x => σ • euclideanLeray (frequency x)
          (euclideanFourierDivergence volume frequency (u t) (u t) x)) p + ν • (Δ (v t)) p) ∧
      (∀ t ≥ 0, Integrable (u t) volume ∧ Integrable (fun x => ‖x‖ * ‖u t x‖) volume) ∧
      (∀ J : E ≃ₗᵢ[ℝ] E, (∀ (c : ℂ) (v : E), J (c • v) = conj c • J v) →
        (∀ y z : E, inner ℂ (J y) (J z) = conj (inner ℂ y z)) →
        (∀ x, J (frequency (-x)) = -frequency x) → (∀ x, J (g x) = g x) →
        ∀ t ≥ 0, (fun x => J (u t (-x))) =ᵐ[volume] u t) ∧
      ∀ t ≥ 0, ∀ x, HasDerivAt (fun s => u s x)
        (σ • euclideanLeray (frequency x) (euclideanFourierDivergence volume frequency (u t) (u t) x) -
          (a*‖x‖^2) • u t x) t := by
  intro a σ A₀ hd hsmall
  let m := Module.finrank ℝ V + 1
  have hm : Module.finrank ℝ V < 2*m := by dsimp [m]; omega
  obtain ⟨i, K, C, hi, hC, hc, hKn, hKr, z, hz, _, htrace, hjoint, hlifts, hderivs, hsmooth, he⟩ :=
    global_smooth_mild_with_fourier_trace hfreq hnorm hm hν g hd hsmall
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨u, hzero, hrep, hlong, hode⟩ :=
    global_mild_path_has_classical_fourier_modes (m := m+1) hfreq ha σ hC i _ hi z hz K hc hKn
      (fun t ht Y Z => (hKr t ht Y Z).mono (fun x hx => hx.trans (smul_comm _ _ _))) he
  let v (t : ℝ) := 𝓕⁻ (fun x : V => (((1 + ‖x‖) ^ (m+1) : ℝ))⁻¹ • z t x)
  have hv (t : ℝ) (ht : 0 ≤ t) : v t = 𝓕⁻ (u t) := funext (Real.fourierInv_congr_ae (hrep t ht).symm)
  have hh (r : ℝ) (hr : 0 < r) (y : V) := hasDerivAt_inverse_projected_mode_path (m := m)
    hfreq hnorm (by dsimp [m]; omega) ha.le σ hz hrep (𝓕 g) hzero hode hr y
  have hd (r : ℝ) (hr : 0 < r) (y : V) := (hh r hr y).1.congr_of_eventuallyEq
    ((lt_mem_nhds hr).mono fun s hs => congrFun (hv s hs.le) y)
  have hmeas (t : ℝ) (ht : 0 ≤ t) : AEStronglyMeasurable (u t) volume := by
    apply AEStronglyMeasurable.congr _ (hrep t ht).symm
    exact (show Measurable (fun x : V => (((1+‖x‖)^(m+1) : ℝ))⁻¹) by fun_prop).aestronglyMeasurable.smul
      (Lp.memLp (z t)).aestronglyMeasurable
  have hmom (t : ℝ) (ht : 0 ≤ t) (j : ℕ) (hj : j ≤ 2) : Integrable (fun x => ‖x‖^j * ‖u t x‖) volume := by
    have hdim : Module.finrank ℝ V < 2 * Module.finrank ℝ V := by omega
    apply (integrable_moment_inverse_weighted_state hdim 2 (z t) j hj).congr
    filter_upwards [hrep t ht] with x hx
    rw [hx]
  refine ⟨u, v, hzero, htrace, hjoint, ?_, ?_, hderivs, fun t ht => ⟨hv t ht, hsmooth t ht⟩,
    fun t _ => hlong t, ?_, ?_, ?_, ?_, hode⟩
  · let w (x : V) := (1 + ‖x‖) ^ (m+1)
    have hmass : (∫⁻ x, ‖(w x)⁻¹ • i x‖ₑ / ‖x‖ₑ) = A₀ := by
      apply lintegral_congr_ae
      filter_upwards [hi] with x hx
      change (w x)⁻¹ • i x = (𝓕 g) x at hx
      simp only [hx]
    have hfin := hmass.trans_ne (schwartz_inverse_mass_ne_top (by omega) g)
    have hs : ‖σ‖ * (∫⁻ x, ‖(w x)⁻¹ • i x‖ₑ / ‖x‖ₑ).toReal < a := by rwa [hmass]
    have hb := global_mild_weighted_norm_bound hfreq hnorm hm ha σ hC i K hc hKn hKr z hz he hfin hs
    exact ⟨m+1,z,_,fun t ht => ⟨hb t ht,hrep t ht⟩⟩
  · intro n
    obtain ⟨Z, hZ, hZrep⟩ := hlifts n
    obtain ⟨L, hL, _⟩ := exists_lower_fourier_weight (E := E) (volume : Measure V) (m+1)
    refine ⟨fun t => L (Z t), L.continuous.comp hZ, fun t ht => ?_⟩
    have hh := lower_fourier_weight_unweight L hL n (Z t)
    rw [Nat.add_comm n (m+1)] at hh
    exact ((hrep t ht).trans (hZrep t ht)).trans hh.symm
  · intro t ht p
    refine ⟨hd t ht p, (hh t ht p).2.1.congr_of_eventuallyEq ?_⟩
    have hn : ∀ᶠ y : ℝ × V in 𝓝 (t,p), 0 < y.1 := continuousAt_fst.preimage_mem_nhds (Ioi_mem_nhds ht)
    exact hn.mono fun y hy => (hd y.1 hy y.2).deriv

  · intro t ht p
    rw [(hd t ht p).deriv, hv t ht.le]
    exact inverse_projected_diffusion_eq_laplacian (hmeas t ht.le) (hmom t ht.le) (hh t ht p).2.2 ν p
  · intro t ht
    refine ⟨(integrable_norm_iff (hmeas t ht)).mp ?_, ?_⟩
    · simpa only [pow_zero, one_mul] using hmom t ht 0 (by decide)
    · simpa only [pow_one] using hmom t ht 1 (by decide)
  · intro J hJ hinner hfreqJ hg
    have him : conj σ = -σ := by dsimp [σ]; simp [map_ofNat, mul_neg]
    exact global_mild_hermitian_symmetry J hJ hinner frequency hfreqJ him ha hC (m+1)
      K i z g u hc hKn hKr hi hg hz he hrep

open scoped Laplacian in
theorem exists_global_projected_physical_evolution {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(V, E)) :
    let a := ν * (2 * Real.pi) ^ 2
    let σ : ℂ := -(2 * Real.pi) * Complex.I
    let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
    1 < Module.finrank ℝ V → ‖σ‖ * A₀.toReal < a →
    ∃ (u : ℝ → V → E) (v : ℝ → V → E), u 0 = (𝓕 g : 𝓢(V,E)) ∧ v 0 = g ∧
      Continuous (fun p : ℝ × V => v p.1 p.2) ∧
      (∀ t ≥ 0, v t = 𝓕⁻ (u t) ∧ ContDiff ℝ (⊤ : ℕ∞) (v t)) ∧
      (∀ t ≥ 0, ∀ x, inner ℂ (frequency x) (u t x) =
        Real.exp (-((a*‖x‖^2)*t)) • inner ℂ (frequency x) ((𝓕 g) x)) ∧
      (∀ t > 0, ∀ p, HasDerivAt (fun s => v s p)
        (𝓕⁻ (fun x => σ • euclideanLeray (frequency x)
          (euclideanFourierDivergence volume frequency (u t) (u t) x) - (a*‖x‖^2) • u t x) p) t ∧
        ContinuousAt (fun y : ℝ × V => deriv (fun s => v s y.2) y.1) (t,p)) ∧
      (∀ t > 0, ∀ p, deriv (fun s => v s p) t =
        𝓕⁻ (fun x => σ • euclideanLeray (frequency x)
          (euclideanFourierDivergence volume frequency (u t) (u t) x)) p + ν • (Δ (v t)) p) ∧
      (∀ t ≥ 0, Integrable (u t) volume ∧ Integrable (fun x => ‖x‖ * ‖u t x‖) volume) ∧
      ∀ t ≥ 0, ∀ x, HasDerivAt (fun s => u s x)
        (σ • euclideanLeray (frequency x) (euclideanFourierDivergence volume frequency (u t) (u t) x) -
          (a*‖x‖^2) • u t x) t := by
  intro a σ A₀ hd hsmall
  obtain ⟨u, v, hu, hv, hc, _, _, _, hreg, hlong, ht, he, hm, _, hode⟩ :=
    projected_evolution_with_symmetry hfreq hnorm hν g hd hsmall
  exact ⟨u, v, hu, hv, hc, hreg, hlong, ht, he, hm, hode⟩

theorem exists_global_schwartz_physical_time_derivative {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(V, E)) :
    let a := ν * (2 * Real.pi) ^ 2
    let σ : ℂ := -(2 * Real.pi) * Complex.I
    let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
    1 < Module.finrank ℝ V → ‖σ‖ * A₀.toReal < a →
    ∃ (u : ℝ → V → E) (v : ℝ → V → E), u 0 = (𝓕 g : 𝓢(V,E)) ∧ v 0 = g ∧
      Continuous (fun p : ℝ × V => v p.1 p.2) ∧
      (∀ t ≥ 0, v t = 𝓕⁻ (u t) ∧ ContDiff ℝ (⊤ : ℕ∞) (v t)) ∧
      (∀ t ≥ 0, ∀ x, inner ℂ (frequency x) (u t x) =
        Real.exp (-((a*‖x‖^2)*t)) • inner ℂ (frequency x) ((𝓕 g) x)) ∧
      (∀ t > 0, ∀ p, HasDerivAt (fun s => v s p)
        (𝓕⁻ (fun x => σ • euclideanLeray (frequency x)
          (euclideanFourierDivergence volume frequency (u t) (u t) x) - (a*‖x‖^2) • u t x) p) t ∧
        ContinuousAt (fun y : ℝ × V => deriv (fun s => v s y.2) y.1) (t,p)) ∧
      ∀ t ≥ 0, ∀ x, HasDerivAt (fun s => u s x)
        (σ • euclideanLeray (frequency x) (euclideanFourierDivergence volume frequency (u t) (u t) x) -
          (a*‖x‖^2) • u t x) t := by
  intro a σ A₀ hd hsmall
  obtain ⟨u, v, hzero, htrace, hc, hreg, hlong, htime, _, _, hode⟩ :=
    exists_global_projected_physical_evolution hfreq hnorm hν g hd hsmall
  exact ⟨u, v, hzero, htrace, hc, hreg, hlong, htime, hode⟩

/-- For sufficiently small inverse Fourier mass there is one global projected
mode solution with the exact Schwartz Fourier trace. Its inverse is the jointly
continuous, spatially smooth physical field at every nonnegative time. -/
theorem exists_global_schwartz_fourier_mode_solution {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(V, E)) :
    let a := ν * (2 * Real.pi) ^ 2
    let σ : ℂ := -(2 * Real.pi) * Complex.I
    let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
    1 < Module.finrank ℝ V → ‖σ‖ * A₀.toReal < a →
    ∃ (u : ℝ → V → E) (v : ℝ → V → E), u 0 = (𝓕 g : 𝓢(V,E)) ∧ v 0 = g ∧
      Continuous (fun p : ℝ × V => v p.1 p.2) ∧
      (∀ t ≥ 0, v t = 𝓕⁻ (u t) ∧ ContDiff ℝ (⊤ : ℕ∞) (v t)) ∧
      (∀ t ≥ 0, ∀ x, inner ℂ (frequency x) (u t x) =
        Real.exp (-((a*‖x‖^2)*t)) • inner ℂ (frequency x) ((𝓕 g) x)) ∧
      ∀ t ≥ 0, ∀ x, HasDerivAt (fun s => u s x)
        (σ • euclideanLeray (frequency x) (euclideanFourierDivergence volume frequency (u t) (u t) x) -
          (a*‖x‖^2) • u t x) t := by
  intro a σ A₀ hd hsmall
  obtain ⟨u, v, hzero, htrace, hc, hreg, hlong, _, hode⟩ :=
    exists_global_schwartz_physical_time_derivative hfreq hnorm hν g hd hsmall
  exact ⟨u, v, hzero, htrace, hc, hreg, hlong, hode⟩

open scoped Laplacian in
/-- The global solution in the coordinate complexification of real Euclidean
space has the physical viscous term and the coordinate flux divergence
on the same trajectory. -/
theorem exists_global_euclidean_coordinate_flux {d : ℕ} (hd : 1 < d)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℂ (Fin d))) :
    let V := EuclideanSpace ℝ (Fin d)
    let E := EuclideanSpace ℂ (Fin d)
    let a := ν * (2*Real.pi)^2
    let c := 2 * (Real.pi : ℂ) * Complex.I
    let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
    ‖c‖ * A₀.toReal < a →
    ∃ (u : ℝ → V → E) (v : ℝ → V → E), u 0 = (𝓕 g : 𝓢(V,E)) ∧ v 0 = g ∧
      Continuous (fun p : ℝ × V => v p.1 p.2) ∧
      (∀ t ≥ 0, v t = 𝓕⁻ (u t) ∧ ContDiff ℝ (⊤ : ℕ∞) (v t)) ∧
      (∀ t ≥ 0, ∀ x, inner ℂ (complexFrequency x) (u t x) =
        Real.exp (-((a*‖x‖^2)*t)) • inner ℂ (complexFrequency x) ((𝓕 g) x)) ∧
      ∀ t > 0, ∀ p,
        DifferentiableAt ℝ (fun s => v s p) t ∧
        ContinuousAt (fun y : ℝ × V => deriv (fun s => v s y.2) y.1) (t,p) ∧
        deriv (fun s => v s p) t = 𝓕⁻ (fun x => -c • euclideanLeray (complexFrequency x)
          (euclideanFourierDivergence volume complexFrequency (u t) (u t) x)) p + ν • (Δ (v t)) p ∧
        𝓕⁻ (fun x => c • euclideanFourierDivergence volume complexFrequency (u t) (u t) x) p =
          ∑ i, fderiv ℝ (fun y => (v t y i) • v t y) p (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  intro V E a c A₀ hsmall
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨hfreq, hnorm, hcoord⟩ := complexFrequency_coordinates (d := d)
  have hdim : 1 < Module.finrank ℝ V := by simpa [V] using hd
  have hσ : (-(2 * Real.pi) * Complex.I : ℂ) = -c := by dsimp [c]; push_cast; ring
  obtain ⟨u, v, hzero, htrace, hc, hreg, hlong, htime, he, hmom, _⟩ :=
    exists_global_projected_physical_evolution hfreq hnorm hν g hdim (by simpa only [hσ, norm_neg] using hsmall)
  refine ⟨u, v, hzero, htrace, hc, hreg, hlong, ?_⟩
  intro t ht p
  refine ⟨(htime t ht p).1.differentiableAt, (htime t ht p).2, by simpa only [hσ] using he t ht p, ?_⟩
  obtain ⟨hi, h₁⟩ := hmom t ht.le
  rw [(hreg t ht.le).1]
  simpa only [EuclideanSpace.basisFun_inner] using inverse_fourier_divergence_eq_flux_derivatives
    (EuclideanSpace.basisFun (Fin d) ℝ) (EuclideanSpace.basisFun (Fin d) ℂ) hcoord hi hi h₁ h₁ p

/-- Scalar Fourier pressure for the unprojected tensor divergence. The value
at zero frequency is fixed by the division convention. -/
noncomputable def pressureMode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ξ D : E) : ℂ := -inner ℂ ξ D / ((‖ξ‖^2 : ℝ) : ℂ)

open scoped Convolution in
/-- The pressure multiplier preserves finite Fourier mass and first moment.
Its apparent singularity at the origin cancels the output frequency in
the tensor divergence. -/
theorem integrable_pressure_mode {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {f : V → E} (hf : Integrable f volume) (h₁ : Integrable (fun x => ‖x‖ * ‖f x‖) volume) :
    let D := euclideanFourierDivergence volume frequency f f
    let P (x : V) := pressureMode (frequency x) (D x)
    Integrable D volume ∧ Integrable P volume ∧ Integrable (fun x => ‖x‖ * ‖P x‖) volume := by
  intro D P
  let mul := ContinuousLinearMap.mul ℝ ℝ
  let M := (fun x => ‖f x‖) ⋆[mul] (fun x => ‖f x‖)
  have hM : Integrable M volume := hf.norm.integrable_convolution mul hf.norm
  have hM₁ : Integrable (fun x => ‖x‖ * ‖M x‖) volume :=
    integrable_first_moment_convolution mul hf.norm hf.norm
      (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h₁)
      (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h₁)
  have hM₀ (x : V) : 0 ≤ M x := integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hm : Measurable D := by
    let f' := hf.aestronglyMeasurable.mk f
    have hh : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hd := measurable_euclideanFourierDivergence_path (X := ℝ) volume hfreq
      (hh.comp measurable_snd) (hh.comp measurable_snd)
    unfold D
    rw [euclideanFourierDivergence_congr volume frequency hf.aestronglyMeasurable.ae_eq_mk hf.aestronglyMeasurable.ae_eq_mk]
    exact hd.comp ((measurable_const (a := (0 : ℝ))).prodMk (measurable_id (α := V)))
  have hp : Measurable P := by
    dsimp only [P, pressureMode]
    exact ((continuous_inner (𝕜 := ℂ)).measurable.comp (hfreq.prodMk hm)).neg.div
      (Complex.continuous_ofReal.measurable.comp (hfreq.norm.pow_const 2))
  have hb : ∀ᵐ x ∂(volume : Measure V), ‖D x‖ ≤ ‖frequency x‖ * M x := by
    filter_upwards [hf.norm.ae_convolution_exists mul hf.norm] with x hx
    exact norm_divergence_le_of_integrable_fiber volume frequency x hx.integrable
  have hbP : ∀ᵐ x ∂(volume : Measure V), ‖P x‖ ≤ M x := hb.mono fun x hx => by
    by_cases hz : frequency x = 0
    · simpa [P, pressureMode, hz] using hM₀ x
    · simpa only [P, pressureMode, one_mul, norm_one, div_one] using
        euclidean_pressure_norm_le _ _ hz (1 : ℂ) one_ne_zero hx
  refine ⟨hM₁.mono' hm.aestronglyMeasurable ?_, hM.mono' hp.aestronglyMeasurable hbP,
    hM₁.mono' (continuous_norm.aestronglyMeasurable.mul hp.aestronglyMeasurable.norm) ?_⟩
  · filter_upwards [hb] with x hx
    simpa only [hnorm, Real.norm_of_nonneg (hM₀ _)] using hx
  · filter_upwards [hbP] with x hx
    simpa only [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.norm_of_nonneg (hM₀ _)] using mul_le_mul_of_nonneg_left hx (norm_nonneg x)

/-- Arbitrarily high continuous weighted velocity paths give the physical
pressure all spatial derivatives, jointly continuous up to time zero. -/
theorem inverse_pressure_smooth_of_weighted_paths {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {u : ℝ → V → E}
    (hu : ∀ t ≥ 0, Integrable (u t) volume ∧ Integrable (fun x => ‖x‖ * ‖u t x‖) volume)
    (hlifts : ∀ n : ℕ, ∃ Z : ℝ → Lp E 2 (volume : Measure V), Continuous Z ∧ ∀ t ≥ 0,
      u t =ᵐ[volume] fun x => (((1+‖x‖)^n : ℝ))⁻¹ • Z t x) :
    let P (t : ℝ) (x : V) := pressureMode (frequency x)
      (euclideanFourierDivergence volume frequency (u t) (u t) x)
    (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (𝓕⁻ (P t))) ∧
    ∀ n, ContinuousOn (fun y : ℝ × V => iteratedFDeriv ℝ n (𝓕⁻ (P y.1)) y.2)
      (Set.Ici 0 ×ˢ Set.univ) := by
  intro P
  apply inverse_smooth_of_dominated_moments
  · intro t ht
    exact (integrable_pressure_mode hfreq hnorm (hu t ht).1 (hu t ht).2).2.1.aestronglyMeasurable
  · intro x
    obtain ⟨Z, hZ, hrep⟩ := hlifts 0
    have hc := (continuous_fourier_divergence_at_frequency volume frequency x).comp (hZ.prodMk hZ)
    have hd : ContinuousOn (fun t => euclideanFourierDivergence volume frequency (u t) (u t) x) (Set.Ici 0) := by
      apply hc.continuousOn.congr
      intro t ht
      have hh : u t =ᵐ[volume] (Z t : V → E) := by simpa only [pow_zero, inv_one, one_smul] using hrep t ht
      exact congrFun (euclideanFourierDivergence_congr volume frequency hh hh) x
    exact (continuousOn_const.inner hd).neg.div_const _
  · intro T hT n
    let m := Module.finrank ℝ V + 1
    obtain ⟨Z, hZ, hrep⟩ := hlifts (m+n)
    obtain ⟨B, hB⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := T)).exists_bound_of_continuousOn hZ.continuousOn
    let b (x : V) := (((1+‖x‖)^m : ℝ))⁻¹ * (B*B)
    have hi := integrable_one_add_norm (E := V) (μ := (volume : Measure V))
      (r := (m : ℝ)) (by exact_mod_cast Nat.lt_succ_self (Module.finrank ℝ V))
    refine ⟨b, (hi.mul_const (B*B)).congr ?_, ?_⟩
    · filter_upwards with x
      simp only [b, Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖), Real.rpow_natCast]
    intro t ht x
    let w := (((1+‖x‖)^(m+n) : ℝ))⁻¹
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have hD := weighted_fourier_divergence_bound volume frequency (m+n) (Z t) (Z t)
      (hrep t ht.1) (hrep t ht.1) x
    rw [mul_assoc] at hD
    have hP : ‖P t x‖ ≤ w * (‖Z t‖ * ‖Z t‖) := by
      by_cases hx : frequency x = 0
      · simp only [P, pressureMode, hx, inner_zero_left, neg_zero, zero_div, norm_zero]
        positivity
      · simpa only [P, pressureMode, one_mul, norm_one, div_one] using
          euclidean_pressure_norm_le _ _ hx (1 : ℂ) one_ne_zero hD
    have hw' : ‖x‖^n * w ≤ (((1+‖x‖)^m : ℝ))⁻¹ := by
      dsimp [w]
      rw [pow_add, mul_inv_rev, ← mul_assoc]
      apply mul_le_of_le_one_left (by positivity)
      apply (mul_inv_le_iff₀ (by positivity)).mpr
      simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg x) (by linarith : ‖x‖ ≤ 1+‖x‖) n
    calc
      _ ≤ ‖x‖^n * (w * (‖Z t‖ * ‖Z t‖)) := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = (‖x‖^n * w) * (‖Z t‖ * ‖Z t‖) := (mul_assoc _ _ _).symm
      _ ≤ b x := mul_le_mul hw' (mul_self_le_mul_self (norm_nonneg _) (hB t ht)) (by positivity) (by positivity)

/-- In coordinates the longitudinal part of the tensor forcing is the
physical gradient of the inverse Fourier pressure. -/
theorem inverse_leray_pressure_gradient {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} (hf : Integrable f volume)
    (h₁ : Integrable (fun x => ‖x‖ * ‖f x‖) volume) :
    let V := EuclideanSpace ℝ (Fin d)
    let D := euclideanFourierDivergence volume complexFrequency f f
    let P (x : V) := pressureMode (complexFrequency x) (D x)
    let c := 2 * (Real.pi : ℂ) * Complex.I
    ContDiff ℝ 1 (𝓕⁻ P) ∧ ∀ (p : V) (i : Fin d),
      (𝓕⁻ (fun x => -c • euclideanLeray (complexFrequency x) (D x)) p) i =
        -(𝓕⁻ (fun x => c • D x) p) i - fderiv ℝ (𝓕⁻ P) p (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  intro V D P c
  obtain ⟨hfreq, hnorm, _⟩ := complexFrequency_coordinates (d := d)
  obtain ⟨hD, hP, hP₁⟩ := integrable_pressure_mode hfreq hnorm hf h₁
  have hreg : ContDiff ℝ 1 (𝓕 P) := by
    apply Real.contDiff_fourier (N := (1 : ℕ∞))
    intro j hj
    have hj' : j ≤ 1 := by exact_mod_cast hj
    interval_cases j
    · simpa only [pow_zero, one_mul] using hP.norm
    · simpa only [pow_one] using hP₁
  refine ⟨?_, ?_⟩
  · have hh : 𝓕⁻ P = (𝓕 P) ∘ (fun x : V => -x) := funext (Real.fourierInv_eq_fourier_neg P)
    rw [hh]
    exact hreg.comp contDiff_id.neg
  intro p i
  let G (x : V) := c • P x • complexFrequency x
  have hG : Integrable G volume := by
    apply (hP₁.const_mul ‖c‖).mono' ((hP.aestronglyMeasurable.smul hfreq.aestronglyMeasurable).const_smul c)
    filter_upwards with x
    change ‖c • P x • complexFrequency x‖ ≤ ‖c‖ * (‖x‖ * ‖P x‖)
    simp only [norm_smul, hnorm, mul_comm ‖P x‖, le_refl]
  let k (x : V) := Complex.exp (((2 * Real.pi * inner ℝ x p : ℝ) : ℂ) * Complex.I)
  have hk : Continuous k := by unfold k; fun_prop
  have hn (x : V) : ‖k x‖ = 1 := by simp [k, Complex.norm_exp]
  have hi {F : V → EuclideanSpace ℂ (Fin d)} (hF : Integrable F volume) :
      Integrable (fun x => k x • F x) volume := by
    refine hF.norm.mono' (hk.aestronglyMeasurable.smul hF.aestronglyMeasurable) ?_
    filter_upwards with x
    simp only [norm_smul, hn, one_mul, le_refl]
  have hsplit : 𝓕⁻ (fun x => -c • euclideanLeray (complexFrequency x) (D x)) p =
      -(𝓕⁻ (fun x => c • D x) p) - 𝓕⁻ G p := by
    simp only [Real.fourierInv_eq']
    change _ = -(∫ x, k x • c • D x) - ∫ x, k x • G x
    have hcd : Integrable (fun x => c • D x) volume := hD.smul c
    have hneg : Integrable (fun x => -(k x • c • D x)) volume := (hi hcd).neg
    rw [← integral_neg, ← integral_sub hneg (hi hG)]
    apply integral_congr_ae
    filter_upwards with x
    change k x • (-c) • euclideanLeray (complexFrequency x) (D x) =
      -(k x • c • D x) - k x • c • P x • complexFrequency x
    simp only [P, pressureMode, euclideanLeray, neg_div, neg_smul, smul_sub, smul_neg]
  have hgrad : (𝓕⁻ G p) i = fderiv ℝ (𝓕⁻ P) p (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    let B := innerSL ℂ (EuclideanSpace.basisFun (Fin d) ℂ i)
    rw [directional_inverse_fourier hP hP₁, Real.fourierInv_eq', Real.fourierInv_eq']
    change (∫ x, k x • G x) i = ∫ x, k x • c • (inner ℝ x (EuclideanSpace.basisFun (Fin d) ℝ i)) • P x
    rw [← EuclideanSpace.basisFun_inner (Fin d) ℂ (∫ x, k x • G x) i]
    change B (∫ x, k x • G x) = _
    rw [← B.integral_comp_comm (hi hG)]
    apply integral_congr_ae
    filter_upwards with x
    change inner ℂ _ (k x • c • P x • complexFrequency x) = _
    simp only [inner_smul_right, EuclideanSpace.basisFun_inner,
      complexFrequency, smul_eq_mul, Complex.real_smul]
    change k x * (c * (P x * ((x i : ℝ) : ℂ))) = k x * (c * (((inner ℝ x (EuclideanSpace.basisFun (Fin d) ℝ i)) : ℂ) * P x))
    rw [EuclideanSpace.inner_basisFun_real]
    ring
  rw [hsplit, ← hgrad]
  rfl

theorem inner_complexFrequency_eq_sum {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℂ (Fin d)) :
    inner ℂ (complexFrequency x) u = ∑ i, (x i : ℂ) * u i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [complexFrequency, dotProduct, mul_comm]

/-- Fourier transversality forces the physical divergence to vanish
pointwise when the Fourier amplitude has finite first moment. -/
theorem divergence_inverse_fourier_eq_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} (hf : Integrable f volume)
    (h₁ : Integrable (fun x => ‖x‖ * ‖f x‖) volume)
    (hperp : ∀ x, inner ℂ (complexFrequency x) (f x) = 0)
    (p : EuclideanSpace ℝ (Fin d)) :
    ∑ i, (fderiv ℝ (𝓕⁻ f) p (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0 := by
  let V := EuclideanSpace ℝ (Fin d)
  let c := 2 * (Real.pi : ℂ) * Complex.I
  let k (x : V) := Complex.exp (((2 * Real.pi * inner ℝ x p : ℝ) : ℂ) * Complex.I)
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let B (i : Fin d) := innerSL ℂ (EuclideanSpace.basisFun (Fin d) ℂ i)
  let H (i : Fin d) (x : V) := k x • c • (inner ℝ x (e i)) • f x
  have hk : Continuous k := by unfold k; fun_prop
  have hn (x : V) : ‖k x‖ = 1 := by simp [k, Complex.norm_exp]
  have hi (i : Fin d) : Integrable (H i) volume := by
    have hm := (show Continuous (fun x : V => inner ℝ x (e i)) by fun_prop).aestronglyMeasurable.smul hf.aestronglyMeasurable
    apply (h₁.const_mul (‖c‖*‖e i‖)).mono' (hk.aestronglyMeasurable.smul (hm.const_smul c))
    filter_upwards with x
    change ‖k x • c • inner ℝ x (e i) • f x‖ ≤ (‖c‖*‖e i‖)*(‖x‖*‖f x‖)
    simp only [norm_smul, hn, one_mul]
    calc
      _ ≤ ‖c‖*((‖x‖*‖e i‖)*‖f x‖) := by gcongr; exact norm_inner_le_norm _ _
      _ = _ := by ring
  have he (i : Fin d) : (fderiv ℝ (𝓕⁻ f) p (e i)) i = ∫ x, B i (H i x) := by
    rw [directional_inverse_fourier hf h₁, Real.fourierInv_eq']
    change (∫ x, H i x) i = _
    rw [← EuclideanSpace.basisFun_inner (Fin d) ℂ (∫ x, H i x) i]
    exact ((B i).integral_comp_comm (hi i)).symm
  change ∑ i, (fderiv ℝ (𝓕⁻ f) p (e i)) i = 0
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => (B i).integrable_comp (hi i))]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change ∑ i, inner ℂ (EuclideanSpace.basisFun (Fin d) ℂ i) (k x • c • inner ℝ x (e i) • f x) = 0
  have hcoord (i : Fin d) : inner ℝ x (e i) = x i := EuclideanSpace.inner_basisFun_real _ _ _
  simp only [inner_smul_right, EuclideanSpace.basisFun_inner, hcoord, ← Finset.mul_sum]
  change k x * (c * ∑ i, (x i : ℂ) * f x i) = 0
  rw [← inner_complexFrequency_eq_sum x (f x), hperp, mul_zero, mul_zero]

open LineDeriv in
/-- A divergence-free physical Schwartz datum has transverse Fourier modes
at every frequency. -/
theorem transverse_fourier_of_divergence_free {d : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℂ (Fin d)))
    (hdiv : ∀ p, ∑ i, (fderiv ℝ g p (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0)
    (x : EuclideanSpace ℝ (Fin d)) : inner ℂ (complexFrequency x) ((𝓕 g) x) = 0 := by
  let V := EuclideanSpace ℝ (Fin d)
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let c := 2 * (Real.pi : ℂ) * Complex.I
  let F (i : Fin d) := ∂_{e i} g
  let k (y : V) := Complex.exp (((-2 * Real.pi * inner ℝ y x : ℝ) : ℂ) * Complex.I)
  let B (i : Fin d) := innerSL ℂ (EuclideanSpace.basisFun (Fin d) ℂ i)
  have hc : Continuous k := by unfold k; fun_prop
  have hn (y : V) : ‖k y‖ = 1 := by simp [k, Complex.norm_exp]
  have hi (i : Fin d) : Integrable (fun y => k y • F i y) volume := by
    refine (F i).integrable.norm.mono' (hc.aestronglyMeasurable.smul (F i).integrable.aestronglyMeasurable) ?_
    filter_upwards with y
    simp only [norm_smul, hn, one_mul, le_refl]
  have he (i : Fin d) : (𝓕 (F i) x) i = ∫ y, B i (k y • F i y) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    change (∫ y, k y • F i y) i = _
    rw [← EuclideanSpace.basisFun_inner (Fin d) ℂ (∫ y, k y • F i y) i]
    exact ((B i).integral_comp_comm (hi i)).symm
  have hsum : ∑ i, (𝓕 (F i) x) i = 0 := by
    simp_rw [he]
    rw [← integral_finsetSum _ (fun i _ => (B i).integrable_comp (hi i))]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    change ∑ i, inner ℂ (EuclideanSpace.basisFun (Fin d) ℂ i) (k y • F i y) = 0
    simp only [inner_smul_right, EuclideanSpace.basisFun_inner, ← Finset.mul_sum]
    change k y * (∑ i, (fderiv ℝ g y (e i)) i) = 0
    rw [hdiv, mul_zero]
  have hsymbol (i : Fin d) : (𝓕 (F i) x) i = c * ((x i : ℂ) * (𝓕 g) x i) := by
    unfold F
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    change (c • (SchwartzMap.smulLeftCLM _ (inner ℝ · (e i)) (𝓕 g) x)) i = _
    have ht : (inner ℝ · (e i)).HasTemperateGrowth := ((innerSL ℝ).flip (e i)).hasTemperateGrowth
    rw [SchwartzMap.smulLeftCLM_apply_apply ht, EuclideanSpace.inner_basisFun_real]
    rfl
  simp_rw [hsymbol] at hsum
  rw [← Finset.mul_sum, ← inner_complexFrequency_eq_sum] at hsum
  have hne : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  exact (mul_eq_zero.mp hsum).resolve_left hne

/-- For a divergence-free field the physical tensor-flux divergence is
the advective derivative in coordinates. -/
theorem flux_eq_advection_of_divergence_free {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)} {p : EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ v p)
    (hdiv : ∑ i, (fderiv ℝ v p (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0) :
    ∑ i, fderiv ℝ (fun y => (v y i) • v y) p (EuclideanSpace.basisFun (Fin d) ℝ i) =
      ∑ i, (v p i) • fderiv ℝ v p (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have he (i : Fin d) : fderiv ℝ (fun y => (v y i) • v y) p (e i) =
      (v p i) • fderiv ℝ v p (e i) + (fderiv ℝ v p (e i)) i • v p := by
    let B := (innerSL ℂ (EuclideanSpace.basisFun (Fin d) ℂ i)).restrictScalars ℝ
    have hh := B.hasFDerivAt.comp p hv.hasFDerivAt
    have hcomp (y : EuclideanSpace ℝ (Fin d)) : B (v y) = v y i :=
      EuclideanSpace.basisFun_inner (Fin d) ℂ (v y) i
    have h := hh.smul hv.hasFDerivAt
    change HasFDerivAt (fun y => B (v y) • v y) _ p at h
    simp_rw [hcomp] at h
    rw [h.fderiv]
    change _ + B (fderiv ℝ v p (e i)) • v p = _
    rw [show B (fderiv ℝ v p (e i)) = (fderiv ℝ v p (e i)) i from EuclideanSpace.basisFun_inner (Fin d) ℂ (fderiv ℝ v p (e i)) i]
    change B (v p) • fderiv ℝ v p (e i) + (fderiv ℝ v p (e i)) i • v p = _
    rw [hcomp]
  change ∑ i, fderiv ℝ (fun y => (v y i) • v y) p (e i) = _
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, hdiv, zero_smul, add_zero]

/-- Hermitian Fourier velocity gives real pressure after inversion, including
the prescribed zero-mode convention. -/
theorem inverse_pressure_real_of_hermitian {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (hf : (fun x => velocityConjugation d (f (-x))) =ᵐ[volume] f) :
    let D := euclideanFourierDivergence volume complexFrequency f f
    let P (x : EuclideanSpace ℝ (Fin d)) := pressureMode (complexFrequency x) (D x)
    ∀ p, conj (𝓕⁻ P p) = 𝓕⁻ P p := by
  intro D P p
  let J := velocityConjugation d
  have hD (x : EuclideanSpace ℝ (Fin d)) : J (D (-x)) = -D x := by
    have hh := conjugate_reflect_fourier_divergence volume J velocityConjugation_smul
      velocityConjugation_inner complexFrequency velocityConjugation_frequency f f x
    rw [euclideanFourierDivergence_congr volume complexFrequency hf hf] at hh
    exact hh
  have hP (x : EuclideanSpace ℝ (Fin d)) : conj (P (-x)) = P x := by
    have hn := complexFrequency_coordinates (d := d) |>.2.1
    simp only [P, pressureMode, map_div₀, map_neg, Complex.conj_ofReal, hn, norm_neg]
    rw [← velocityConjugation_inner, velocityConjugation_frequency, hD, inner_neg_left, inner_neg_right, neg_neg]
  have h := conjugate_inverse_fourier Complex.conjLIE (fun a z => map_mul conj a z) P p
  exact h.trans (Real.fourierInv_congr_ae (Eventually.of_forall hP) p)

/-- A measurable family of bilinear maps with an L² bound on its
operator norms lifts to one bounded bilinear map into L². -/
theorem exists_L2_bilinear_of_pointwise_bound {X H E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X}
    (A : X → H →L[ℝ] H →L[ℝ] E) {b : X → ℝ} (hb : MemLp b 2 μ)
    (hm : ∀ U W, AEStronglyMeasurable (fun x => A x U W) μ)
    (hn : ∀ U W, ∀ᵐ x ∂μ, ‖A x U W‖ ≤ ‖U‖ * ‖W‖ * ‖b x‖) :
    ∃ B : H →L[ℝ] H →L[ℝ] Lp E 2 μ, ∀ U W, (B U W : X → E) =ᵐ[μ] fun x => A x U W := by
  have mem (U W : H) : MemLp (fun x => A x U W) 2 μ := by
    apply (hb.norm.const_mul (‖U‖ * ‖W‖)).of_le (hm U W)
    filter_upwards [hn U W] with x hx
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ ‖U‖ * ‖W‖ * ‖b x‖)] using hx
  let B (U W : H) := (mem U W).toLp (fun x => A x U W)
  have he (U W : H) : (B U W : X → E) =ᵐ[μ] fun x => A x U W := (mem U W).coeFn_toLp
  let L : H →ₗ[ℝ] H →ₗ[ℝ] Lp E 2 μ := LinearMap.mk₂ ℝ B
    (fun U V W => Lp.ext (by
      filter_upwards [he (U+V) W, he U W, he V W, Lp.coeFn_add (B U W) (B V W)] with x h hU hV hsum
      simp only [h, hsum, Pi.add_apply, hU, hV, map_add, add_apply]))
    (fun c U W => Lp.ext (by
      filter_upwards [he (c • U) W, he U W, Lp.coeFn_smul c (B U W)] with x h hU hc
      simp only [h, hc, Pi.smul_apply, hU, map_smul, smul_apply]))
    (fun U V W => Lp.ext (by
      filter_upwards [he U (V+W), he U V, he U W, Lp.coeFn_add (B U V) (B U W)] with x h hV hW hsum
      simp only [h, hsum, Pi.add_apply, hV, hW, map_add]))
    (fun c U W => Lp.ext (by
      filter_upwards [he U (c • W), he U W, Lp.coeFn_smul c (B U W)] with x h hW hc
      simp only [h, hc, Pi.smul_apply, hW, map_smul]))
  have hnorm (U W : H) : ‖L U W‖ ≤ ‖hb.toLp b‖ * ‖U‖ * ‖W‖ := by
    change ‖B U W‖ ≤ _
    rw [mul_rotate]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he U W, hb.coeFn_toLp, hn U W] with x h h' hx
    simpa only [h, h'] using hx
  exact ⟨L.mkContinuous₂ _ hnorm, he⟩


/-- Applying a Fourier symbol to the unheated quadratic divergence gives a
bounded bilinear operator from a higher pair of weights to a lower weight. -/
theorem exists_weighted_divergence_symbol_operator {V E F : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {frequency : V → E} (hfreq : Measurable frequency) (M : V → E →L[ℝ] F)
    (hM : ∀ f : V → E, Measurable f → Measurable (fun x => M x (f x)))
    (k loss m : ℕ) (hm : Module.finrank ℝ V < 2*m)
    (hbound : ∀ x z c, 0 ≤ c → ‖z‖ ≤ ‖frequency x‖ * c → ‖M x z‖ ≤ (1+‖x‖)^loss * c) :
    let H := Lp E 2 (volume : Measure V)
    let w (n : ℕ) (x : V) := (1+‖x‖)^n
    let f (U : H) (x : V) := (w (k+loss+m) x)⁻¹ • U x
    ∃ B : H →L[ℝ] H →L[ℝ] Lp F 2 (volume : Measure V), ∀ U W,
      (B U W : V → F) =ᵐ[volume] fun x => w k x • M x (euclideanFourierDivergence volume frequency (f U) (f W) x) := by
  intro H w f
  obtain ⟨L, hL, _⟩ := exists_lower_fourier_weight (E := E) (volume : Measure V) (k+loss+m)
  let A (x : V) : H →L[ℝ] H →L[ℝ] F := w k x •
    ((ContinuousLinearMap.compL ℝ H E F (M x)).comp ((fourierDivergenceAtFrequencyCLM volume frequency x).bilinearComp L L))
  have he (x : V) (U W : H) : A x U W = w k x • M x (euclideanFourierDivergence volume frequency (f U) (f W) x) := by
    change w k x • M x (euclideanFourierDivergence volume frequency (L U) (L W) x) = _
    rw [euclideanFourierDivergence_congr volume frequency (hL U) (hL W)]
  let b (x : V) := (w m x)⁻¹
  have hb : MemLp b 2 volume := memLp_polynomialWeight_inv hm
  have hmeas (U W : H) : AEStronglyMeasurable (fun x => A x U W) volume := by
    have hf (U : H) : Measurable (f U) :=
      (show Measurable (fun x : V => (w (k+loss+m) x)⁻¹) by dsimp [w]; fun_prop).smul (Lp.stronglyMeasurable U).measurable
    have hh := measurable_euclideanFourierDivergence_path (X := ℝ) volume hfreq
      ((hf U).comp measurable_snd) ((hf W).comp measurable_snd)
    have hD := hh.comp ((measurable_const (a := (0 : ℝ))).prodMk (measurable_id (α := V)))
    simp_rw [he]
    exact ((show Measurable (w k) by dsimp [w]; fun_prop).smul (hM _ hD)).aestronglyMeasurable
  have hnorm (U W : H) : ∀ᵐ x ∂volume, ‖A x U W‖ ≤ ‖U‖ * ‖W‖ * ‖b x‖ := by
    filter_upwards with x
    have hw (n : ℕ) : 0 < w n x := by dsimp [w]; positivity
    have hh := weighted_fourier_divergence_bound volume frequency (k+loss+m) U W
      (f := f U) (g := f W) EventuallyEq.rfl EventuallyEq.rfl x
    rw [mul_assoc] at hh
    have h := hbound x _ _ (by positivity) hh
    rw [he, norm_smul, Real.norm_of_nonneg (hw k).le, Real.norm_of_nonneg (inv_nonneg.mpr (hw m).le)]
    apply (mul_le_mul_of_nonneg_left h (hw k).le).trans_eq
    dsimp [w]
    rw [pow_add, pow_add]
    field_simp
  obtain ⟨B, hB⟩ := exists_L2_bilinear_of_pointwise_bound A hb hmeas hnorm
  exact ⟨B, fun U W => (hB U W).trans (Eventually.of_forall fun x => he x U W)⟩


/-- If every frequency path is continuous, the L² slices have a jointly
measurable representative agreeing at every time outside one null set. -/
theorem exists_measurable_fibrewise_continuous_rep {V E : Type*}
    [MeasurableSpace V] [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure V} (A : ℝ → Lp E 2 μ) (f : ℝ → V → E)
    (hc : ∀ x, Continuous (fun t => f t x)) (he : ∀ t, (A t : V → E) =ᵐ[μ] f t) :
    ∃ G : ℝ × V → E, Measurable G ∧ ∀ᵐ x ∂μ, ∀ t, G (t,x) = f t x := by
  classical
  let hId : StronglyMeasurable (id : ℝ → ℝ) := stronglyMeasurable_id
  let S := hId.approx
  let F (n : ℕ) := (S n).map A
  obtain ⟨G, hG, hlim⟩ := exists_measurable_limit_selector
    (fun n => measurable_uncurry_simple_L2 (F n))
  refine ⟨G, hG, ?_⟩
  have hh (n : ℕ) : ∀ᵐ x ∂μ, ∀ t : (S n).range, A t x = f t x :=
    ae_all_iff.mpr fun t => he t
  filter_upwards [ae_all_iff.mpr hh] with x hx
  intro t
  apply hlim
  have h := ((hc x).tendsto t).comp (hId.tendsto_approx t)
  exact h.congr fun n => (hx n ⟨S n t, (S n).mem_range_self t⟩).symm

/-- A continuous L² lift of the pointwise time derivative differentiates
the L² path on the closed half-line, including its initial right derivative. -/
theorem hasDerivWithinAt_L2_of_mode_ode {V E : Type*} [MeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure V} [SigmaFinite μ] {Z A : ℝ → Lp E 2 μ} (hA : Continuous A)
    {u D : ℝ → V → E} (hZ : ∀ t ≥ 0, (Z t : V → E) =ᵐ[μ] u t)
    (hrep : ∀ t ≥ 0, (A t : V → E) =ᵐ[μ] D t)
    (hc : ∀ x, ContinuousOn (fun t => D t x) (Set.Ici 0))
    (hode : ∀ t ≥ 0, ∀ x, HasDerivAt (fun s => u s x) (D t x) t) :
    ∀ t ≥ 0, HasDerivWithinAt Z (A t) (Set.Ici 0) t := by
  let r (t : ℝ) := max t 0
  have hr : Continuous r := continuous_id.max continuous_const
  have hr0 (t : ℝ) : 0 ≤ r t := le_max_right _ _
  obtain ⟨G, hG, he⟩ := exists_measurable_fibrewise_continuous_rep (fun t => A (r t))
    (fun t x => D (r t) x) (fun x => (hc x).comp_continuous hr hr0) (fun t => hrep _ (hr0 t))
  have hprim (t : ℝ) (ht : 0 ≤ t) : Z t = Z 0 + ∫ s in 0..t, A s := by
    have hi := hA.intervalIntegrable (μ := volume) 0 t
    have hrep' : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), (A s : V → E) =ᵐ[μ] fun x => G (s,x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      apply (hrep s hs.1.le).trans
      filter_upwards [he] with x hx
      simpa only [r, max_eq_left hs.1.le] using (hx s).symm
    have hI := integral_L2_ae_eq_integral_fiber_of_stronglyMeasurable (f := fun s x => G (s,x)) hi.1 hG.stronglyMeasurable hrep'
    rw [intervalIntegral.integral_of_le ht]
    apply Lp.ext
    filter_upwards [hZ t ht, hZ 0 le_rfl, hI, he, Lp.coeFn_add (Z 0) (∫ s in Set.Ioc 0 t, A s)]
      with x hzt hz0 hIx hGx hadd
    rw [hzt, hadd, Pi.add_apply, hz0, hIx]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s hs => hode s (Set.uIcc_of_le ht ▸ hs).1 x)
      (((hc x).mono (fun s hs => hs.1)).intervalIntegrable_of_Icc ht)
    rw [intervalIntegral.integral_of_le ht] at hFTC
    have heq : ∫ s in Set.Ioc 0 t, G (s,x) = ∫ s in Set.Ioc 0 t, D s x := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      simpa only [r, max_eq_left hs.1.le] using hGx s
    rw [heq, hFTC]
    abel
  intro t ht
  have hh := (intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable 0 t)
    hA.stronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt).const_add (Z 0)
  exact hh.hasDerivWithinAt.congr (fun s hs => hprim s hs) (hprim t ht)

/-- Two extra polynomial weights absorb the symbol of the Laplacian. -/
theorem exists_weighted_diffusion_operator {V E : Type*}
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure V) :
    ∃ Q : Lp E 2 μ →L[ℝ] Lp E 2 μ, ∀ U, (Q U : V → E) =ᵐ[μ] fun x =>
      (‖x‖^2 * (((1+‖x‖)^2 : ℝ))⁻¹) • U x := by
  let b (x : V) := ‖x‖^2 * (((1+‖x‖)^2 : ℝ))⁻¹
  have hb : MemLp b ⊤ μ := by
    refine memLp_top_of_bound (by dsimp [b]; fun_prop) 1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by dsimp [b]; positivity)]
    apply (mul_inv_le_iff₀ (by positivity)).mpr
    simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg x) (by linarith : ‖x‖ ≤ 1+‖x‖) 2
  let B : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨B.holderL μ ⊤ 2 2 (hb.toLp b), fun U => ?_⟩
  filter_upwards [B.coeFn_holder (r := 2) (hb.toLp b) U, hb.coeFn_toLp] with x hx hbx
  change (B.holder 2 (hb.toLp b) U : V → E) x = _
  rw [hx, hbx]
  rfl

/-- All polynomially weighted lifts of the same classical Fourier evolution
are smooth in time on the closed half-line. The quadratic term at each
weight acts on higher weighted paths, allowing induction on time derivatives. -/
theorem smooth_weighted_paths_of_projected_mode_ode {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {frequency : V → E} (hfreq : Measurable frequency) (hnorm : ∀ x, ‖frequency x‖ = ‖x‖)
    {σ : ℂ} {a : ℝ} {u : ℝ → V → E} {Z : ℕ → ℝ → Lp E 2 (volume : Measure V)}
    (hZ : ∀ k, Continuous (Z k)) (hrep : ∀ k t, 0 ≤ t → u t =ᵐ[volume]
      fun x => (((1+‖x‖)^k : ℝ))⁻¹ • Z k t x)
    (hode : ∀ t ≥ 0, ∀ x, HasDerivAt (fun s => u s x)
      (σ • euclideanLeray (frequency x) (euclideanFourierDivergence volume frequency (u t) (u t) x) -
        (a*‖x‖^2) • u t x) t) :
    ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (Z k) (Set.Ici 0) := by
  let w (k : ℕ) (x : V) := (1+‖x‖)^k
  let m := Module.finrank ℝ V + 1
  let M (x : V) := ((Submodule.span ℂ {frequency x})ᗮ.starProjection).restrictScalars ℝ
  have hM (x : V) (z : E) : M x z = euclideanLeray (frequency x) z := by rw [euclideanLeray_eq_starProjection]; rfl
  have hm (f : V → E) (hf : Measurable f) : Measurable (fun x => M x (f x)) := by
    simp_rw [hM]
    exact measurable_euclideanLeray hfreq hf
  have hb (x : V) (z : E) (c : ℝ) (hc : 0 ≤ c) (h : ‖z‖ ≤ ‖frequency x‖*c) :
      ‖M x z‖ ≤ (1+‖x‖)^1*c := by
    rw [hnorm] at h
    exact ((Submodule.span ℂ {frequency x})ᗮ.norm_starProjection_apply_le _).trans
      (h.trans (mul_le_mul_of_nonneg_right (by rw [pow_one]; linarith) hc))
  choose B hB using fun k => exists_weighted_divergence_symbol_operator hfreq M hm k 1 m
    (by dsimp [m]; omega) hb
  obtain ⟨Q, hQ⟩ := exists_weighted_diffusion_operator (E := E) (volume : Measure V)
  let A (k : ℕ) (t : ℝ) := σ • B k (Z (k+1+m) t) (Z (k+1+m) t) - a • Q (Z (k+2) t)
  let D (t : ℝ) (x : V) := σ • euclideanLeray (frequency x)
    (euclideanFourierDivergence volume frequency (u t) (u t) x) - (a*‖x‖^2) • u t x
  have hzero (t : ℝ) (ht : 0 ≤ t) : (Z 0 t : V → E) =ᵐ[volume] u t := by
    simpa only [pow_zero, inv_one, one_smul] using (hrep 0 t ht).symm
  have hDc (x : V) : ContinuousOn (fun t => D t x) (Set.Ici 0) := by
    have hc := (continuous_fourier_divergence_at_frequency volume frequency x).comp ((hZ 0).prodMk (hZ 0))
    have hj : ContinuousOn (fun t => M x (euclideanFourierDivergence volume frequency (u t) (u t) x)) (Set.Ici 0) := by
      apply ((M x).continuous.comp hc).continuousOn.congr
      intro t ht
      exact congrArg (M x) (congrFun (euclideanFourierDivergence_congr volume frequency
        (hzero t ht).symm (hzero t ht).symm) x)
    simp_rw [hM] at hj
    have hu : ContinuousOn (fun t => u t x) (Set.Ici 0) := fun t ht => (hode t ht x).continuousAt.continuousWithinAt
    exact (hj.const_smul σ).sub (hu.const_smul _)
  have hz (k : ℕ) (t : ℝ) (ht : 0 ≤ t) : (Z k t : V → E) =ᵐ[volume] fun x => w k x • u t x := by
    filter_upwards [hrep k t ht] with x hx
    rw [hx, smul_smul, mul_inv_cancel₀ (by dsimp [w]; positivity : w k x ≠ 0), one_smul]
  have hder (k : ℕ) : ∀ t ≥ 0, HasDerivWithinAt (Z k) (A k t) (Set.Ici 0) t := by
    apply hasDerivWithinAt_L2_of_mode_ode (u := fun t x => w k x • u t x)
      (D := fun t x => w k x • D t x) _ (hz k) _ (fun x => (hDc x).const_smul _)
      (fun t ht x => (hode t ht x).const_smul _)
    · exact (((B k).continuous₂.comp ((hZ _).prodMk (hZ _))).const_smul σ).sub
        ((Q.continuous.comp (hZ _)).const_smul a)
    · intro t ht
      let y := Z (k+1+m) t
      let z := Z (k+2) t
      filter_upwards [Lp.coeFn_sub (σ • B k y y) (a • Q z), Lp.coeFn_smul σ (B k y y),
        Lp.coeFn_smul a (Q z), hB k y y, hQ z, hz (k+2) t ht] with x h₀ h₁ h₂ h₃ h₄ h₅
      change (σ • B k y y - a • Q z) x = _
      rw [h₀, Pi.sub_apply, h₁, h₂, Pi.smul_apply, Pi.smul_apply, h₃, h₄, h₅, hM,
        ← euclideanFourierDivergence_congr volume frequency (hrep (k+1+m) t ht) (hrep (k+1+m) t ht)]
      dsimp only [D]
      rw [smul_sub, smul_comm σ]
      congr 1
      simp only [w, smul_smul, pow_add]
      congr 1
      field_simp
  have hs (n : ℕ) : ∀ k, ContDiffOn ℝ n (Z k) (Set.Ici 0) := by
    induction n with
    | zero => intro k; exact contDiffOn_zero.mpr (hZ k).continuousOn
    | succ n ih =>
      intro k
      have hA : ContDiffOn ℝ n (A k) (Set.Ici 0) :=
        ((((B k).contDiff.comp_contDiffOn (ih (k+1+m))).clm_apply (ih (k+1+m))).const_smul σ).sub
          ((Q.contDiff.comp_contDiffOn (ih _)).const_smul a)
      change ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (Z k) (Set.Ici 0)
      apply (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).2
      refine ⟨fun t ht => (hder k t ht).differentiableWithinAt, by simp, hA.congr ?_⟩
      exact fun t ht => (hder k t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  exact fun k => contDiffOn_infty.mpr (fun n => hs n k)

set_option backward.isDefEq.respectTransparency false in
/-- Each weighted pressure slice is a smooth time path in L² when the
velocity lifts have this property. The zero-frequency pressure is zero. -/
theorem smooth_pressure_lifts_of_smooth_velocity_lifts {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {frequency : V → E} (hfreq : Measurable frequency) {u : ℝ → V → E}
    {Z : ℕ → ℝ → Lp E 2 (volume : Measure V)}
    (hs : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (Z k) (Set.Ici 0))
    (hrep : ∀ k t, 0 ≤ t → u t =ᵐ[volume] fun x => (((1+‖x‖)^k : ℝ))⁻¹ • Z k t x) :
    ∀ k : ℕ, ∃ Y : ℝ → Lp ℂ 2 (volume : Measure V), ContDiffOn ℝ (⊤ : ℕ∞) Y (Set.Ici 0) ∧
      ∀ t ≥ 0, (fun x => pressureMode (frequency x) (euclideanFourierDivergence volume frequency (u t) (u t) x)) =ᵐ[volume]
        fun x => (((1+‖x‖)^k : ℝ))⁻¹ • Y t x := by
  let M (x : V) := (-(((‖frequency x‖^2 : ℝ) : ℂ))⁻¹) • (innerSL ℂ (frequency x)).restrictScalars ℝ
  have he (x : V) (z : E) : M x z = pressureMode (frequency x) z := by
    change -_⁻¹ * inner ℂ _ _ = -inner ℂ _ _ / _
    ring
  have hm (f : V → E) (hf : Measurable f) : Measurable (fun x => M x (f x)) := by
    simp_rw [he, pressureMode]
    exact ((continuous_inner (𝕜 := ℂ)).measurable.comp (hfreq.prodMk hf)).neg.div
      (Complex.continuous_ofReal.measurable.comp (hfreq.norm.pow_const 2))
  have hb (x : V) (z : E) (c : ℝ) (hc : 0 ≤ c) (h : ‖z‖ ≤ ‖frequency x‖ * c) :
      ‖M x z‖ ≤ (1+‖x‖)^0*c := by
    rw [he, pow_zero, one_mul]
    by_cases hx : frequency x = 0
    · simpa only [pressureMode, hx, inner_zero_left, neg_zero, zero_div, norm_zero] using hc
    · simpa only [pressureMode, one_mul, norm_one, div_one] using euclidean_pressure_norm_le _ _ hx (1 : ℂ) one_ne_zero h
  intro k
  let m := Module.finrank ℝ V + 1
  obtain ⟨B, hB⟩ := exists_weighted_divergence_symbol_operator hfreq M hm k 0 m (by dsimp [m]; omega) hb
  let N := k+0+m
  have hBB : ContDiff ℝ (⊤ : ℕ∞) B := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Lp E 2 (volume : Measure V))
    (F := Lp E 2 (volume : Measure V) →L[ℝ] Lp ℂ 2 (volume : Measure V)) B
  refine ⟨fun t => B (Z N t) (Z N t), (hBB.comp_contDiffOn (hs N)).clm_apply (hs N), ?_⟩
  intro t ht
  filter_upwards [hB (Z N t) (Z N t)] with x hx
  rw [hx, he, ← euclideanFourierDivergence_congr volume frequency (hrep N t ht) (hrep N t ht),
    smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

set_option backward.isDefEq.respectTransparency false in
open scoped BoundedContinuousFunction in
/-- Each spatial derivative of the inverse field is a smooth time path
in the uniform norm, with time derivatives taken on the closed half-line. -/
theorem smooth_spatial_derivative_paths_of_weighted_lifts {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : ℝ → V → E}
    (hlifts : ∀ k : ℕ, ∃ Z : ℝ → Lp E 2 (volume : Measure V), ContDiffOn ℝ (⊤ : ℕ∞) Z (Set.Ici 0) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] fun x => (((1+‖x‖)^k : ℝ))⁻¹ • Z t x) :
    ∀ n : ℕ, ∃ F : ℝ → (V →ᵇ (V [×n]→L[ℝ] E)), ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ici 0) ∧
      ∀ t ≥ 0, ∀ x, F t x = iteratedFDeriv ℝ n (𝓕⁻ (u t)) x := by
  intro n
  let m := Module.finrank ℝ V + 1
  obtain ⟨B, hB⟩ := exists_inverse_spatial_derivative_operator (V := V) (E := E) (m := m) (by dsimp [m]; omega) n
  obtain ⟨Z, hs, hZ⟩ := hlifts (m+n)
  have hBB : ContDiff ℝ (⊤ : ℕ∞) B := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Lp E 2 (volume : Measure V))
    (F := V →ᵇ (V [×n]→L[ℝ] E)) B
  refine ⟨fun t => B (Z t), hBB.comp_contDiffOn hs, fun t ht x => ?_⟩
  rw [hB, funext (Real.fourierInv_congr_ae (hZ t ht))]

open scoped BoundedContinuousFunction in
/-- Each spatial derivative is a smooth time path in the uniform norm on
bounded continuous multilinear fields over physical space. -/
def SmoothSpatialDerivativePaths {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → V → E) : Prop :=
  ∀ n : ℕ, ∃ F : ℝ → (V →ᵇ (V [×n]→L[ℝ] E)), ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ici 0) ∧
    ∀ t ≥ 0, ∀ x, F t x = iteratedFDeriv ℝ n (v t) x

open scoped BoundedContinuousFunction in
theorem SmoothSpatialDerivativePaths.postcomp {V E F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (R : E →L[ℝ] F) {v : ℝ → V → E}
    (hv : SmoothSpatialDerivativePaths v) (hs : ∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (v t)) :
    SmoothSpatialDerivativePaths (fun t => R ∘ v t) := by
  intro n
  obtain ⟨B, hB, he⟩ := hv n
  let L := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => V) E F R
  let Q := L.compLeftContinuousBounded V
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := V →ᵇ (V [×n]→L[ℝ] E)) (F := V →ᵇ (V [×n]→L[ℝ] F)) Q
  refine ⟨fun t => Q (B t), hQ.comp_contDiffOn hB, fun t ht x => ?_⟩
  change R.compContinuousMultilinearMap (B t x) = _
  rw [he t ht, R.iteratedFDeriv_comp_left (hs t ht).contDiffAt
    (show ((n : ℕ∞) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)]

/-- Operator-norm continuity of the candidate derivative promotes
differentiability on each input vector to operator-norm differentiability. -/
theorem hasFDerivAt_operator_of_apply {V H E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : V → H →L[ℝ] E}
    {D : V → H →L[ℝ] V →L[ℝ] E} {p : V} (hc : ContinuousAt D p)
    (hd : ∀ q U, HasFDerivAt (fun y => A y U) (D q U) q) :
    HasFDerivAt A (D p).flip p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := (Metric.continuousAt_iff (α := V) (β := H →L[ℝ] V →L[ℝ] E)).mp hc ε hε
  filter_upwards [Metric.ball_mem_nhds p hδ] with y hy
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg _))
  intro U
  have hh := (convex_ball p δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun q _ => (hd q U).hasFDerivWithinAt) (φ := D p U) (C := ε * ‖U‖)
    (fun q hq => by
      change ‖(D q - D p) U‖ ≤ _
      exact ((D q - D p).le_opNorm U).trans
        (mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm (D q) (D p)]; exact (hball hq).le) (norm_nonneg U)))
    (Metric.mem_ball_self hδ) hy
  exact hh.trans_eq (by ring)


set_option maxHeartbeats 800000 in
open scoped BoundedContinuousFunction in
/-- Uniform bounds on the spatial derivatives give joint smoothness of a
field that depends linearly on a normed-space parameter. -/
theorem contDiff_uncurry_of_bounded_spatial_derivatives {V H E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (f : H → V → E)
    (hf : ∀ U, ContDiff ℝ (n+1 : ℕ) (f U))
    (hB : ∀ j ≤ n+1, ∃ B : H →L[ℝ] (V →ᵇ (V [×j]→L[ℝ] E)),
      ∀ U x, B U x = iteratedFDeriv ℝ j (f U) x) :
    ContDiff ℝ n (fun z : H × V => f z.1 z.2) := by
  classical
  let _ (j : ℕ) : NormedAddCommGroup (V [×j]→L[ℝ] E) := inferInstance
  let _ (j : ℕ) : NormedSpace ℝ (V [×j]→L[ℝ] E) := inferInstance
  let _ (j : ℕ) : NormedAddCommGroup (V →ᵇ (V [×j]→L[ℝ] E)) := inferInstance
  let _ (j : ℕ) : NormedSpace ℝ (V →ᵇ (V [×j]→L[ℝ] E)) := inferInstance
  let _ (j : ℕ) : NormedAddCommGroup (V →L[ℝ] (V [×j]→L[ℝ] E)) := inferInstance
  let _ (j : ℕ) : NormedSpace ℝ (V →L[ℝ] (V [×j]→L[ℝ] E)) := inferInstance
  let _ (j : ℕ) : NormedAddCommGroup (H →L[ℝ] (V [×j]→L[ℝ] E)) := inferInstance
  let _ (j : ℕ) : NormedSpace ℝ (H →L[ℝ] (V [×j]→L[ℝ] E)) := inferInstance
  let B (j : ℕ) : H →L[ℝ] (V →ᵇ (V [×j]→L[ℝ] E)) := if hj : j ≤ n+1 then (hB j hj).choose else 0
  have he (j : ℕ) (hj : j ≤ n+1) (U : H) (x : V) : B j U x = iteratedFDeriv ℝ j (f U) x := by
    simpa only [B, dif_pos hj] using (hB j hj).choose_spec U x
  let A (j : ℕ) (x : V) : H →L[ℝ] (V [×j]→L[ℝ] E) := (BoundedContinuousFunction.evalCLM ℝ x).comp (B j)
  let C (j : ℕ) := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => V) E).toContinuousLinearEquiv.toContinuousLinearMap
  let T (j : ℕ) : (H →L[ℝ] (V [×j+1]→L[ℝ] E)) →L[ℝ] (H →L[ℝ] V →L[ℝ] (V [×j]→L[ℝ] E)) :=
    ContinuousLinearMap.compL ℝ H ((V [×j+1]→L[ℝ] E)) (V →L[ℝ] (V [×j]→L[ℝ] E)) (C j)
  have he' (j : ℕ) (hj : j ≤ n+1) (U : H) (x : V) :
      A j x U = iteratedFDeriv ℝ j (f U) x := he j hj U x
  have hd (j : ℕ) (hj : j ≤ n) (p : V) (U : H) :
      HasFDerivAt (fun x => A j x U) (T j (A (j+1) p) U) p := by
    have hh := ((hf U).differentiable_iteratedFDeriv (m := j) (by exact_mod_cast Nat.lt_succ_of_le hj) p).hasFDerivAt
    rw [fderiv_iteratedFDeriv] at hh
    simp_rw [he' j (by omega) U]
    change HasFDerivAt _ (C j (A (j+1) p U)) p
    rw [he' (j+1) (by omega) U]
    exact hh
  have hc (j : ℕ) (hj : j ≤ n) : Continuous (A j) := by
    let _ : NormedAddCommGroup (H →L[ℝ] (V →ᵇ (V [×j+1]→L[ℝ] E))) := inferInstance
    apply LipschitzWith.continuous (f := A j) (K := ‖B (j+1)‖₊)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro U
    have hb (p : V) : ‖T j (A (j+1) p) U‖ ≤ ‖B (j+1)‖ * ‖U‖ := by
      change ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => V) E) (B (j+1) U p)‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact ((B (j+1) U).norm_coe_le_norm p).trans ((B (j+1)).le_opNorm U)
    have hh := (convex_univ (𝕜 := ℝ) (E := V)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun p _ => (hd j hj p U).hasFDerivWithinAt) (fun p _ => hb p) (Set.mem_univ y) (Set.mem_univ x)
    exact hh.trans_eq (by change _ = ‖B (j+1)‖ * ‖x-y‖ * ‖U‖; ring)
  have hreg (k : ℕ) : ∀ j, j+k ≤ n → ContDiff ℝ k (A j) := by
    induction k with
    | zero => intro j h; exact contDiff_zero.mpr (hc j (by omega))
    | succ k ih =>
      intro j hj
      let S := (ContinuousLinearMap.flipₗᵢ ℝ H V ((V [×j]→L[ℝ] E))).toContinuousLinearEquiv.toContinuousLinearMap
      have hnext := ih (j+1) (by omega)
      have hd' (p : V) : HasFDerivAt (A j) (S (T j (A (j+1) p))) p := by
        apply hasFDerivAt_operator_of_apply (D := fun q => T j (A (j+1) q))
        · exact ((T j).continuous.comp (hc (j+1) (by omega))).continuousAt
        · exact hd j (by omega)
      change ContDiff ℝ ((k : WithTop ℕ∞)+1) (A j)
      apply contDiff_succ_iff_fderiv.mpr
      refine ⟨fun p => (hd' p).differentiableAt, by simp, ?_⟩
      rw [show fderiv ℝ (A j) = fun p => S (T j (A (j+1) p)) from funext (fun p => (hd' p).fderiv)]
      have ht := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (k : ℕ)) (E := H →L[ℝ] (V [×j+1]→L[ℝ] E))
        (F := H →L[ℝ] V →L[ℝ] (V [×j]→L[ℝ] E)) (T j)
      exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := H →L[ℝ] V →L[ℝ] (V [×j]→L[ℝ] E))
        (F := V →L[ℝ] H →L[ℝ] (V [×j]→L[ℝ] E)) S).comp (ht.comp hnext)
  have h := ((hreg n 0 (by omega)).comp contDiff_snd).clm_apply (contDiff_fst (F := V))
  let C₀ := (continuousMultilinearCurryFin0 ℝ V E).toContinuousLinearEquiv.toContinuousLinearMap
  have heq : (fun z : H × V => f z.1 z.2) = C₀ ∘ (fun z : H × V => A 0 z.2 z.1) := by
    funext z
    change f z.1 z.2 = C₀ (A 0 z.2 z.1)
    rw [he' 0 (by omega)]
    rfl
  rw [heq]
  exact C₀.contDiff.comp h


/-- Continuous smooth time lifts at all Fourier weights yield joint
spacetime smoothness of the inverse field on the closed half-space. -/
theorem contDiffOn_inverse_of_smooth_weighted_lifts {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : ℝ → V → E}
    (hlifts : ∀ k : ℕ, ∃ Z : ℝ → Lp E 2 (volume : Measure V), ContDiffOn ℝ (⊤ : ℕ∞) Z (Set.Ici 0) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] fun x => (((1+‖x‖)^k : ℝ))⁻¹ • Z t x) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × V => 𝓕⁻ (u z.1) z.2) (Set.Ici 0 ×ˢ Set.univ) := by
  apply contDiffOn_infty.mpr
  intro n
  let m := Module.finrank ℝ V + 1
  let N := m + (n+1)
  let H := Lp E 2 (volume : Measure V)
  let f (U : H) := 𝓕⁻ (fun x : V => (((1+‖x‖)^N : ℝ))⁻¹ • U x)
  have hdim : Module.finrank ℝ V < 2*m := by dsimp [m]; omega
  have hf : ContDiff ℝ n (fun z : H × V => f z.1 z.2) := by
    apply contDiff_uncurry_of_bounded_spatial_derivatives n f
      (fun U => contDiff_inverse_weighted_state hdim (n+1) U)
    intro j hj
    have hexp : N - j + j = N := by dsimp [N]; omega
    obtain ⟨B, hB⟩ := exists_inverse_spatial_derivative_operator (V := V) (E := E)
      (m := N-j) (by dsimp [N]; omega) j
    refine ⟨B, fun U x => ?_⟩
    simpa only [hexp] using hB U x
  obtain ⟨Z, hZ, he⟩ := hlifts N
  have hz : ContDiffOn ℝ n (fun z : ℝ × V => Z z.1) (Set.Ici 0 ×ˢ Set.univ) :=
    (hZ.of_le (show ((n : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top)).comp
      contDiffOn_fst (fun _ hx => hx.1)
  apply (hf.comp_contDiffOn (hz.prodMk contDiffOn_snd)).congr
  intro z hz
  exact Real.fourierInv_congr_ae (he z.1 hz.1) z.2

open scoped Laplacian in
/-- Complex-valued Euclidean velocity and scalar pressure satisfy the
unforced momentum and incompressibility equations for solenoidal Schwartz
data with sufficiently small inverse Fourier mass. -/
private theorem global_velocity_pressure_with_joint_derivatives {d : ℕ} (hd : 1 < d)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℂ (Fin d)))
    (hdiv : ∀ p, ∑ i, (fderiv ℝ g p (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0) :
    let V := EuclideanSpace ℝ (Fin d)
    let E := EuclideanSpace ℂ (Fin d)
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let a := ν * (2*Real.pi)^2
    let c := 2 * (Real.pi : ℂ) * Complex.I
    let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
    ‖c‖ * A₀.toReal < a →
    ∃ (v : ℝ → V → E) (P : ℝ → V → ℂ), v 0 = g ∧ HasControlledFourierSpectrum v ∧ Continuous (fun z : ℝ × V => v z.1 z.2) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × V => v z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × V => P z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
      SmoothSpatialDerivativePaths v ∧ SmoothSpatialDerivativePaths P ∧
      (∀ n, ContinuousOn (fun z : ℝ × V => iteratedFDeriv ℝ n (v z.1) z.2)
        (Set.Ici 0 ×ˢ Set.univ)) ∧
      (∀ n, ContinuousOn (fun z : ℝ × V => iteratedFDeriv ℝ n (P z.1) z.2)
        (Set.Ici 0 ×ˢ Set.univ)) ∧
      (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (v t) ∧ ContDiff ℝ (⊤ : ℕ∞) (P t) ∧
        ∀ p, ∑ i, (fderiv ℝ (v t) p (e i)) i = 0) ∧
      ((∀ x, velocityConjugation d (g x) = g x) → ∀ t ≥ 0, ∀ p,
        velocityConjugation d (v t p) = v t p ∧ conj (P t p) = P t p) ∧
      ∀ t > 0, ∀ p, DifferentiableAt ℝ (fun s => v s p) t ∧
        ContinuousAt (fun z : ℝ × V => deriv (fun s => v s z.2) z.1) (t,p) ∧
        ∀ i, (deriv (fun s => v s p) t) i +
          (∑ j, (v t p j) • fderiv ℝ (v t) p (e j)) i =
          (ν • (Δ (v t)) p) i - fderiv ℝ (P t) p (e i) := by
  intro V E e a c A₀ hsmall
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨hfreq, hnorm, hcoord⟩ := complexFrequency_coordinates (d := d)
  have hdim : 1 < Module.finrank ℝ V := by simpa [V] using hd
  have hσ : (-(2 * Real.pi) * Complex.I : ℂ) = -c := by dsimp [c]; ring
  obtain ⟨u, v, _, htrace, hc, hb, hlifts, hderivs, hreg, hlong, htime, he, hmom, hsym, hode⟩ :=
    projected_evolution_with_symmetry hfreq hnorm hν g hdim (by simpa only [hσ, norm_neg] using hsmall)
  let D (t : ℝ) := euclideanFourierDivergence volume complexFrequency (u t) (u t)
  let P (t : ℝ) := 𝓕⁻ (fun x => pressureMode (complexFrequency x) (D t x))
  have hsplit (t : ℝ) (ht : 0 ≤ t) := inverse_leray_pressure_gradient (hmom t ht).1 (hmom t ht).2
  have hperp (t : ℝ) (ht : 0 ≤ t) (x : V) : inner ℂ (complexFrequency x) (u t x) = 0 := by
    rw [hlong t ht x, transverse_fourier_of_divergence_free g hdiv x, smul_zero]
  have hinc (t : ℝ) (ht : 0 ≤ t) (p : V) : ∑ i, (fderiv ℝ (v t) p (e i)) i = 0 := by
    rw [(hreg t ht).1]
    exact divergence_inverse_fourier_eq_zero (hmom t ht).1 (hmom t ht).2 (hperp t ht) p
  obtain ⟨hPs, hPj⟩ := inverse_pressure_smooth_of_weighted_paths hfreq hnorm hmom hlifts
  choose Z hZ hZrep using hlifts
  have htimeZ := smooth_weighted_paths_of_projected_mode_ode hfreq hnorm hZ hZrep hode
  have hliftP := smooth_pressure_lifts_of_smooth_velocity_lifts hfreq htimeZ hZrep
  have hliftU (k : ℕ) : ∃ U : ℝ → Lp E 2 (volume : Measure V), ContDiffOn ℝ (⊤ : ℕ∞) U (Set.Ici 0) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] fun x => (((1+‖x‖)^k : ℝ))⁻¹ • U t x :=
    ⟨Z k, htimeZ k, hZrep k⟩
  have hpathP : SmoothSpatialDerivativePaths P := smooth_spatial_derivative_paths_of_weighted_lifts hliftP
  have hpathU := smooth_spatial_derivative_paths_of_weighted_lifts (u := u) hliftU
  have hjP := contDiffOn_inverse_of_smooth_weighted_lifts hliftP
  have hjU := contDiffOn_inverse_of_smooth_weighted_lifts (u := u) hliftU
  have hjV : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × V => v z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) :=
    hjU.congr fun z hz => congrFun (hreg z.1 hz.1).1 z.2
  have hpathV : SmoothSpatialDerivativePaths v := by
    intro n
    obtain ⟨F, hF, hval⟩ := hpathU n
    exact ⟨F, hF, fun t ht x => (hreg t ht).1 ▸ hval t ht x⟩
  have hcontrol : HasControlledFourierSpectrum v :=
    ⟨u,fun t ht => ⟨(hmom t ht).1,(hreg t ht).1⟩,fun n => ⟨Z n,hZ n,hZrep n⟩,hb⟩
  refine ⟨v, P, htrace, hcontrol, hc, hjV, hjP, hpathV, hpathP, hderivs, hPj, fun t ht => ⟨(hreg t ht).2, hPs t ht, hinc t ht⟩, ?_, ?_⟩
  · intro hg t ht p
    have hu := hsym (velocityConjugation d) velocityConjugation_smul velocityConjugation_inner
      velocityConjugation_frequency hg t ht
    refine ⟨?_, inverse_pressure_real_of_hermitian (u t) hu p⟩
    rw [(hreg t ht).1, conjugate_inverse_fourier _ velocityConjugation_smul]
    exact Real.fourierInv_congr_ae hu p
  intro t ht p
  refine ⟨(htime t ht p).1.differentiableAt, (htime t ht p).2, ?_⟩
  intro i
  have hflux : 𝓕⁻ (fun x => c • D t x) p = ∑ j, (v t p j) • fderiv ℝ (v t) p (e j) := by
    rw [← flux_eq_advection_of_divergence_free ((hreg t ht.le).2.differentiable (by simp) p) (hinc t ht.le p),
      (hreg t ht.le).1]
    simpa only [EuclideanSpace.basisFun_inner] using inverse_fourier_divergence_eq_flux_derivatives
      e (EuclideanSpace.basisFun (Fin d) ℂ) hcoord (hmom t ht.le).1 (hmom t ht.le).1
      (hmom t ht.le).2 (hmom t ht.le).2 p
  rw [← hflux, he t ht p, hσ]
  change (𝓕⁻ (fun x => -c • euclideanLeray (complexFrequency x) (D t x)) p) i +
    (ν • (Δ (v t)) p) i + (𝓕⁻ (fun x => c • D t x) p) i = _
  rw [(hsplit t ht.le).2 p i]
  dsimp only [P, D]
  abel

open scoped Laplacian in
theorem exists_global_velocity_pressure_preserving_reality {d : ℕ} (hd : 1 < d)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℂ (Fin d)))
    (hdiv : ∀ p, ∑ i, (fderiv ℝ g p (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0) :
    let V := EuclideanSpace ℝ (Fin d)
    let E := EuclideanSpace ℂ (Fin d)
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let a := ν * (2*Real.pi)^2
    let c := 2 * (Real.pi : ℂ) * Complex.I
    let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
    ‖c‖ * A₀.toReal < a →
    ∃ (v : ℝ → V → E) (P : ℝ → V → ℂ), v 0 = g ∧ Continuous (fun z : ℝ × V => v z.1 z.2) ∧
      (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (v t) ∧ ContDiff ℝ 1 (P t) ∧
        ∀ p, ∑ i, (fderiv ℝ (v t) p (e i)) i = 0) ∧
      ((∀ x, velocityConjugation d (g x) = g x) → ∀ t ≥ 0, ∀ p,
        velocityConjugation d (v t p) = v t p ∧ conj (P t p) = P t p) ∧
      ∀ t > 0, ∀ p, DifferentiableAt ℝ (fun s => v s p) t ∧
        ContinuousAt (fun z : ℝ × V => deriv (fun s => v s z.2) z.1) (t,p) ∧
        ∀ i, (deriv (fun s => v s p) t) i +
          (∑ j, (v t p j) • fderiv ℝ (v t) p (e j)) i =
          (ν • (Δ (v t)) p) i - fderiv ℝ (P t) p (e i) := by
  intro V E e a c A₀ hsmall
  obtain ⟨v, P, hv, _, hc, _, _, _, _, _, _, hr, hsym, he⟩ := global_velocity_pressure_with_joint_derivatives hd hν g hdiv hsmall
  exact ⟨v, P, hv, hc, fun t ht => ⟨(hr t ht).1, (hr t ht).2.1.of_le
    (show (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top), (hr t ht).2.2⟩, hsym, he⟩

open scoped Laplacian in
theorem exists_global_complex_velocity_pressure {d : ℕ} (hd : 1 < d)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℂ (Fin d)))
    (hdiv : ∀ p, ∑ i, (fderiv ℝ g p (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0) :
    let V := EuclideanSpace ℝ (Fin d)
    let E := EuclideanSpace ℂ (Fin d)
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let a := ν * (2*Real.pi)^2
    let c := 2 * (Real.pi : ℂ) * Complex.I
    let A₀ := ∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ
    ‖c‖ * A₀.toReal < a →
    ∃ (v : ℝ → V → E) (P : ℝ → V → ℂ), v 0 = g ∧ Continuous (fun z : ℝ × V => v z.1 z.2) ∧
      (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (v t) ∧ ContDiff ℝ 1 (P t) ∧
        ∀ p, ∑ i, (fderiv ℝ (v t) p (e i)) i = 0) ∧
      ∀ t > 0, ∀ p, DifferentiableAt ℝ (fun s => v s p) t ∧
        ContinuousAt (fun z : ℝ × V => deriv (fun s => v s z.2) z.1) (t,p) ∧
        ∀ i, (deriv (fun s => v s p) t) i +
          (∑ j, (v t p j) • fderiv ℝ (v t) p (e j)) i =
          (ν • (Δ (v t)) p) i - fderiv ℝ (P t) p (e i) := by
  intro V E e a c A₀ hsmall
  obtain ⟨v, P, hv, hc, hreg, _, he⟩ := exists_global_velocity_pressure_preserving_reality hd hν g hdiv hsmall
  exact ⟨v, P, hv, hc, hreg, he⟩

/-- Coordinatewise inclusion used to take the Fourier transform of a
real vector-valued Schwartz datum. -/
noncomputable def complexifyVelocity (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.toContinuousLinearMap {
    toFun := complexFrequency
    map_add' := fun x y => by ext i; simp [complexFrequency]
    map_smul' := fun c x => by ext i; simp [complexFrequency, Complex.real_smul] }

/-- Take real parts in each coordinate of a complex velocity. -/
noncomputable def realPartVelocity (d : ℕ) :
    EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 (fun i => (z i).re)
    map_add' := fun x y => by ext i; simp
    map_smul' := fun c x => by ext i; simp [Complex.real_smul] }

open scoped Laplacian in
/-- Real solenoidal Schwartz data of sufficiently small inverse Fourier
mass have real velocity and pressure on all nonnegative times. -/
private theorem global_real_velocity_pressure_with_all_regularity {d : ℕ} (hd : 1 < d)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)))
    (hdiv : ∀ p, ∑ i, (fderiv ℝ g p (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0) :
    let V := EuclideanSpace ℝ (Fin d)
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let gC := SchwartzMap.postcompCLM (complexifyVelocity d) g
    let A₀ := ∫⁻ x, ‖(𝓕 gC) x‖ₑ / ‖x‖ₑ
    ‖2 * (Real.pi : ℂ) * Complex.I‖ * A₀.toReal < ν * (2*Real.pi)^2 →
    ∃ (v : ℝ → V → V) (P : ℝ → V → ℝ), v 0 = g ∧ HasControlledFourierSpectrum (fun t p => complexifyVelocity d (v t p)) ∧
      Continuous (fun z : ℝ × V => v z.1 z.2) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × V => v z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × V => P z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
      SmoothSpatialDerivativePaths v ∧ SmoothSpatialDerivativePaths P ∧
      (∀ n, ContinuousOn (fun z : ℝ × V => iteratedFDeriv ℝ n (v z.1) z.2)
        (Set.Ici 0 ×ˢ Set.univ)) ∧
      (∀ n, ContinuousOn (fun z : ℝ × V => iteratedFDeriv ℝ n (P z.1) z.2)
        (Set.Ici 0 ×ˢ Set.univ)) ∧
      (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (v t) ∧ ContDiff ℝ (⊤ : ℕ∞) (P t) ∧
        ∀ p, ∑ i, (fderiv ℝ (v t) p (e i)) i = 0) ∧
      ∀ t > 0, ∀ p, DifferentiableAt ℝ (fun s => v s p) t ∧
        ContinuousAt (fun z : ℝ × V => deriv (fun s => v s z.2) z.1) (t,p) ∧
        ∀ i, (deriv (fun s => v s p) t + fderiv ℝ (v t) p (v t p)) i =
          (ν • (Δ (v t)) p) i - fderiv ℝ (P t) p (e i) := by
  intro V e gC A₀ hsmall
  let I := complexifyVelocity d
  let R := realPartVelocity d
  have hdivC (p : V) : ∑ i, (fderiv ℝ gC p (e i)) i = 0 := by
    have h := I.hasFDerivAt.comp p g.differentiableAt.hasFDerivAt
    change HasFDerivAt (gC : V → EuclideanSpace ℂ (Fin d)) _ p at h
    rw [h.fderiv]
    change ∑ i, (((fderiv ℝ g p (e i)) i : ℝ) : ℂ) = 0
    rw [← Complex.ofReal_sum, hdiv, Complex.ofReal_zero]
  obtain ⟨v, P, hv₀, hcontrol, hc, hjV, hjP, hpathV, hpathP, hderivs, hPj, hreg, hreal, he⟩ :=
    global_velocity_pressure_with_joint_derivatives hd hν gC hdivC hsmall
  have hinit (x : V) : velocityConjugation d (gC x) = gC x := by
    ext i
    exact Complex.conj_ofReal _
  let u (t : ℝ) := R ∘ v t
  let pr (t : ℝ) := Complex.reCLM ∘ P t
  have hsp (t : ℝ) (ht : 0 ≤ t) (p : V) : DifferentiableAt ℝ (v t) p :=
    (hreg t ht).1.differentiable (by simp) p
  have hdv (t : ℝ) (ht : 0 ≤ t) (p y : V) :
      fderiv ℝ (u t) p y = R (fderiv ℝ (v t) p y) :=
    congrArg (fun L : V →L[ℝ] V => L y) (R.hasFDerivAt.comp p (hsp t ht p).hasFDerivAt).fderiv
  have hdt (t : ℝ) (ht : 0 < t) (p : V) : HasDerivAt (fun s => u s p)
      (R (deriv (fun s => v s p) t)) t := R.hasFDerivAt.comp_hasDerivAt t (he t ht p).1.hasDerivAt
  have hu := hpathV.postcomp R (fun t ht => (hreg t ht).1)
  have hpr := hpathP.postcomp Complex.reCLM (fun t ht => (hreg t ht).2.1)
  have hcontrolReal : HasControlledFourierSpectrum (fun t p => I (u t p)) := by
    obtain ⟨f,hv,hlocal,hbound⟩ := hcontrol
    refine ⟨f,fun t ht => ⟨(hv t ht).1,?_⟩,hlocal,hbound⟩
    rw [← (hv t ht).2]
    funext p
    ext j
    exact Complex.conj_eq_iff_re.mp (congrArg (fun z : EuclideanSpace ℂ (Fin d) => z j) (hreal hinit t ht p).1)
  refine ⟨u, pr, ?_, hcontrolReal, R.continuous.comp hc, R.contDiff.comp_contDiffOn hjV, Complex.reCLM.contDiff.comp_contDiffOn hjP, hu, hpr, ?_, ?_, ?_, ?_⟩
  · funext p
    change R (v 0 p) = g p
    rw [hv₀]
    rfl
  · intro n
    apply ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => V) _ _ R).continuous.comp_continuousOn (hderivs n)).congr
    intro z hz
    exact R.iteratedFDeriv_comp_left (hreg z.1 hz.1).1.contDiffAt
      (show ((n : ℕ∞) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  · intro n
    apply ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => V) _ _ Complex.reCLM).continuous.comp_continuousOn (hPj n)).congr
    intro z hz
    exact Complex.reCLM.iteratedFDeriv_comp_left (hreg z.1 hz.1).2.1.contDiffAt
      (show ((n : ℕ∞) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  · intro t ht
    refine ⟨R.contDiff.comp (hreg t ht).1, Complex.reCLM.contDiff.comp (hreg t ht).2.1, ?_⟩
    intro p
    simp_rw [hdv t ht p]
    change ∑ i, ((fderiv ℝ (v t) p (e i)) i).re = 0
    simpa only [e, map_sum, map_zero, Complex.reCLM_apply] using congrArg Complex.reCLM ((hreg t ht).2.2 p)
  · intro t ht p
    refine ⟨(hdt t ht p).differentiableAt, ?_, ?_⟩
    · have hcont := R.continuous.continuousAt.comp (he t ht p).2.1
      refine hcont.congr_of_eventuallyEq ?_
      have hn : ∀ᶠ z : ℝ × V in 𝓝 (t,p), 0 < z.1 := continuousAt_fst.preimage_mem_nhds (Ioi_mem_nhds ht)
      exact hn.mono fun z hz => (hdt z.1 hz z.2).deriv
    · intro i
      have hR (j : Fin d) : (((u t p j : ℝ) : ℂ)) = v t p j := by
        apply Complex.conj_eq_iff_re.mp
        exact congrArg (fun z : EuclideanSpace ℂ (Fin d) => z j) (hreal hinit t ht.le p).1
      have hadv : fderiv ℝ (u t) p (u t p) = R (∑ j, (v t p j) • fderiv ℝ (v t) p (e j)) := by
        nth_rw 1 [← e.sum_repr (u t p)]
        rw [map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, ← hR j, Complex.coe_smul, map_smul, hdv t ht.le p]
        rfl
      have hlap : (Δ (u t)) p = R ((Δ (v t)) p) :=
        ((hreg t ht.le).1.contDiffAt.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)).laplacian_CLM_comp_left
      have hP := Complex.reCLM.hasFDerivAt.comp p ((hreg t ht.le).2.1.differentiable (by simp) p).hasFDerivAt
      have hpr : fderiv ℝ (pr t) p (e i) = (fderiv ℝ (P t) p (e i)).re :=
        congrArg (fun L : V →L[ℝ] ℝ => L (e i)) hP.fderiv
      rw [(hdt t ht p).deriv, hadv, hlap, hpr]
      change ((deriv (fun s => v s p) t) i).re + ((∑ j, (v t p j) • fderiv ℝ (v t) p (e j)) i).re = ν * (((Δ (v t)) p) i).re - _
      have h := congrArg Complex.re ((he t ht p).2.2 i)
      simpa only [e, Complex.add_re, Complex.sub_re, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

open scoped Laplacian in
/-- Real Euclidean small-inverse-mass data have a global unforced velocity and
pressure jointly smooth up to the initial trace, with controlled Fourier spectrum. -/
theorem exists_global_controlled_smooth_euclidean_solution {d : ℕ} (hd : 1 < d)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)))
    (hdiv : ∀ p, ∑ i, (fderiv ℝ g p (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0) :
    let V := EuclideanSpace ℝ (Fin d)
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let gC := SchwartzMap.postcompCLM (complexifyVelocity d) g
    let A₀ := ∫⁻ x, ‖(𝓕 gC) x‖ₑ / ‖x‖ₑ
    ‖2 * (Real.pi : ℂ) * Complex.I‖ * A₀.toReal < ν * (2*Real.pi)^2 →
    ∃ (v : ℝ → V → V) (P : ℝ → V → ℝ), v 0 = g ∧
      HasControlledFourierSpectrum (fun t p => complexifyVelocity d (v t p)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × V => v z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × V => P z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ t ≥ 0, ∀ p, ∑ i, (fderiv ℝ (v t) p (e i)) i = 0) ∧
      ∀ t > 0, ∀ p i, (deriv (fun s => v s p) t + fderiv ℝ (v t) p (v t p)) i =
        (ν • (Δ (v t)) p) i - fderiv ℝ (P t) p (e i) := by
  intro V e gC A₀ hsmall
  obtain ⟨v, P, h₀, hcontrol, _, hv, hp, _, _, _, _, hreg, he⟩ := global_real_velocity_pressure_with_all_regularity hd hν g hdiv hsmall
  exact ⟨v, P, h₀, hcontrol, hv, hp, fun t ht => (hreg t ht).2.2, fun t ht p => (he t ht p).2.2⟩

open scoped Laplacian in
/-- Real Euclidean small-inverse-mass data have a global unforced velocity and
pressure jointly smooth up to the initial trace. -/
theorem exists_global_smooth_euclidean_solution {d : ℕ} (hd : 1 < d)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)))
    (hdiv : ∀ p, ∑ i, (fderiv ℝ g p (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0) :
    let V := EuclideanSpace ℝ (Fin d)
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let gC := SchwartzMap.postcompCLM (complexifyVelocity d) g
    let A₀ := ∫⁻ x, ‖(𝓕 gC) x‖ₑ / ‖x‖ₑ
    ‖2 * (Real.pi : ℂ) * Complex.I‖ * A₀.toReal < ν * (2*Real.pi)^2 →
    ∃ (v : ℝ → V → V) (P : ℝ → V → ℝ), v 0 = g ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × V => v z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × V => P z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ t ≥ 0, ∀ p, ∑ i, (fderiv ℝ (v t) p (e i)) i = 0) ∧
      ∀ t > 0, ∀ p i, (deriv (fun s => v s p) t + fderiv ℝ (v t) p (v t p)) i =
        (ν • (Δ (v t)) p) i - fderiv ℝ (P t) p (e i) := by
  intro V e gC A₀ hsmall
  obtain ⟨v, P, h₀, _, _, hv, hp, _, _, _, _, hreg, he⟩ := global_real_velocity_pressure_with_all_regularity hd hν g hdiv hsmall
  exact ⟨v, P, h₀, hv, hp, fun t ht => (hreg t ht).2.2, fun t ht p => (he t ht p).2.2⟩

open scoped Laplacian in
theorem exists_global_real_velocity_pressure_with_smooth_derivative_paths {d : ℕ} (hd : 1 < d)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)))
    (hdiv : ∀ p, ∑ i, (fderiv ℝ g p (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0) :
    let V := EuclideanSpace ℝ (Fin d)
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let gC := SchwartzMap.postcompCLM (complexifyVelocity d) g
    let A₀ := ∫⁻ x, ‖(𝓕 gC) x‖ₑ / ‖x‖ₑ
    ‖2 * (Real.pi : ℂ) * Complex.I‖ * A₀.toReal < ν * (2*Real.pi)^2 →
    ∃ (v : ℝ → V → V) (P : ℝ → V → ℝ), v 0 = g ∧ Continuous (fun z : ℝ × V => v z.1 z.2) ∧
      SmoothSpatialDerivativePaths v ∧ SmoothSpatialDerivativePaths P ∧
      (∀ n, ContinuousOn (fun z : ℝ × V => iteratedFDeriv ℝ n (v z.1) z.2)
        (Set.Ici 0 ×ˢ Set.univ)) ∧
      (∀ n, ContinuousOn (fun z : ℝ × V => iteratedFDeriv ℝ n (P z.1) z.2)
        (Set.Ici 0 ×ˢ Set.univ)) ∧
      (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (v t) ∧ ContDiff ℝ (⊤ : ℕ∞) (P t) ∧
        ∀ p, ∑ i, (fderiv ℝ (v t) p (e i)) i = 0) ∧
      ∀ t > 0, ∀ p, DifferentiableAt ℝ (fun s => v s p) t ∧
        ContinuousAt (fun z : ℝ × V => deriv (fun s => v s z.2) z.1) (t,p) ∧
        ∀ i, (deriv (fun s => v s p) t + fderiv ℝ (v t) p (v t p)) i =
          (ν • (Δ (v t)) p) i - fderiv ℝ (P t) p (e i) := by
  intro V e gC A₀ hsmall
  obtain ⟨v, P, hv, _, hc, _, _, hV, hP, hj, hp, hr, he⟩ := global_real_velocity_pressure_with_all_regularity hd hν g hdiv hsmall
  exact ⟨v, P, hv, hc, hV, hP, hj, hp, hr, he⟩

open scoped Laplacian in
theorem exists_global_real_velocity_pressure_with_smooth_spatial_fields {d : ℕ} (hd : 1 < d)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)))
    (hdiv : ∀ p, ∑ i, (fderiv ℝ g p (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0) :
    let V := EuclideanSpace ℝ (Fin d)
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let gC := SchwartzMap.postcompCLM (complexifyVelocity d) g
    let A₀ := ∫⁻ x, ‖(𝓕 gC) x‖ₑ / ‖x‖ₑ
    ‖2 * (Real.pi : ℂ) * Complex.I‖ * A₀.toReal < ν * (2*Real.pi)^2 →
    ∃ (v : ℝ → V → V) (P : ℝ → V → ℝ), v 0 = g ∧ Continuous (fun z : ℝ × V => v z.1 z.2) ∧
      (∀ n, ContinuousOn (fun z : ℝ × V => iteratedFDeriv ℝ n (v z.1) z.2)
        (Set.Ici 0 ×ˢ Set.univ)) ∧
      (∀ n, ContinuousOn (fun z : ℝ × V => iteratedFDeriv ℝ n (P z.1) z.2)
        (Set.Ici 0 ×ˢ Set.univ)) ∧
      (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (v t) ∧ ContDiff ℝ (⊤ : ℕ∞) (P t) ∧
        ∀ p, ∑ i, (fderiv ℝ (v t) p (e i)) i = 0) ∧
      ∀ t > 0, ∀ p, DifferentiableAt ℝ (fun s => v s p) t ∧
        ContinuousAt (fun z : ℝ × V => deriv (fun s => v s z.2) z.1) (t,p) ∧
        ∀ i, (deriv (fun s => v s p) t + fderiv ℝ (v t) p (v t p)) i =
          (ν • (Δ (v t)) p) i - fderiv ℝ (P t) p (e i) := by
  intro V e gC A₀ hsmall
  obtain ⟨v, P, hv, hc, _, _, hj, hp, hr, he⟩ := exists_global_real_velocity_pressure_with_smooth_derivative_paths hd hν g hdiv hsmall
  exact ⟨v, P, hv, hc, hj, hp, hr, he⟩

open scoped Laplacian in
theorem exists_global_real_velocity_pressure_with_joint_derivatives {d : ℕ} (hd : 1 < d)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)))
    (hdiv : ∀ p, ∑ i, (fderiv ℝ g p (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0) :
    let V := EuclideanSpace ℝ (Fin d)
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let gC := SchwartzMap.postcompCLM (complexifyVelocity d) g
    let A₀ := ∫⁻ x, ‖(𝓕 gC) x‖ₑ / ‖x‖ₑ
    ‖2 * (Real.pi : ℂ) * Complex.I‖ * A₀.toReal < ν * (2*Real.pi)^2 →
    ∃ (v : ℝ → V → V) (P : ℝ → V → ℝ), v 0 = g ∧ Continuous (fun z : ℝ × V => v z.1 z.2) ∧
      (∀ n, ContinuousOn (fun z : ℝ × V => iteratedFDeriv ℝ n (v z.1) z.2)
        (Set.Ici 0 ×ˢ Set.univ)) ∧
      (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (v t) ∧ ContDiff ℝ 1 (P t) ∧
        ∀ p, ∑ i, (fderiv ℝ (v t) p (e i)) i = 0) ∧
      ∀ t > 0, ∀ p, DifferentiableAt ℝ (fun s => v s p) t ∧
        ContinuousAt (fun z : ℝ × V => deriv (fun s => v s z.2) z.1) (t,p) ∧
        ∀ i, (deriv (fun s => v s p) t + fderiv ℝ (v t) p (v t p)) i =
          (ν • (Δ (v t)) p) i - fderiv ℝ (P t) p (e i) := by
  intro V e gC A₀ hsmall
  obtain ⟨v, P, hv, hc, hj, _, hr, he⟩ := exists_global_real_velocity_pressure_with_smooth_spatial_fields hd hν g hdiv hsmall
  exact ⟨v, P, hv, hc, hj, fun t ht => ⟨(hr t ht).1, (hr t ht).2.1.of_le
    (show (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top), (hr t ht).2.2⟩, he⟩

open scoped Laplacian in
theorem exists_global_real_velocity_pressure {d : ℕ} (hd : 1 < d)
    {ν : ℝ} (hν : 0 < ν) (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)))
    (hdiv : ∀ p, ∑ i, (fderiv ℝ g p (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0) :
    let V := EuclideanSpace ℝ (Fin d)
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let gC := SchwartzMap.postcompCLM (complexifyVelocity d) g
    let A₀ := ∫⁻ x, ‖(𝓕 gC) x‖ₑ / ‖x‖ₑ
    ‖2 * (Real.pi : ℂ) * Complex.I‖ * A₀.toReal < ν * (2*Real.pi)^2 →
    ∃ (v : ℝ → V → V) (P : ℝ → V → ℝ), v 0 = g ∧ Continuous (fun z : ℝ × V => v z.1 z.2) ∧
      (∀ t ≥ 0, ContDiff ℝ (⊤ : ℕ∞) (v t) ∧ ContDiff ℝ 1 (P t) ∧
        ∀ p, ∑ i, (fderiv ℝ (v t) p (e i)) i = 0) ∧
      ∀ t > 0, ∀ p, DifferentiableAt ℝ (fun s => v s p) t ∧
        ContinuousAt (fun z : ℝ × V => deriv (fun s => v s z.2) z.1) (t,p) ∧
        ∀ i, (deriv (fun s => v s p) t + fderiv ℝ (v t) p (v t p)) i =
          (ν • (Δ (v t)) p) i - fderiv ℝ (P t) p (e i) := by
  intro V e gC A₀ hsmall
  obtain ⟨v, P, hv, hc, _, hr, he⟩ := exists_global_real_velocity_pressure_with_joint_derivatives hd hν g hdiv hsmall
  exact ⟨v, P, hv, hc, hr, he⟩

end Measureman

#print axioms Measureman.euclidean_fourier_pairing
#print axioms Measureman.euclidean_fourier_derivative_pairing
#print axioms Measureman.euclidean_pressure_projection
#print axioms Measureman.euclidean_pressure_norm_le
#print axioms Measureman.memLp_euclidean_pressure
#print axioms Measureman.memLp_euclidean_pressure_of_amplitude
#print axioms Measureman.norm_scalarConvolution_sub_le
#print axioms Measureman.ae_eq_scalarConvolution_of_approximation
#print axioms Measureman.ae_eq_scalarConvolution_of_L2_approximation
#print axioms Measureman.ae_eq_scalarConvolution_of_Lp_limits
#print axioms Measureman.ae_euclidean_L2_fourier_pairing
#print axioms Measureman.ae_euclidean_fourier_pairing_of_physical_limits
#print axioms Measureman.exists_schwartz_weighted_approximation
#print axioms Measureman.integral_norm_le_reciprocalWeight
#print axioms Measureman.norm_fourierInv_le_reciprocalWeight
#print axioms Measureman.memLp_besselWeight_inv
#print axioms Measureman.norm_fourierInv_le_besselWeight
#print axioms Measureman.exists_mul_memLp_norm_le
#print axioms Measureman.tendsto_L2_products
#print axioms Measureman.integrable_of_reciprocalWeight
#print axioms Measureman.norm_fourierInv_sub_le_besselWeight
#print axioms Measureman.besselWeight_approximation_controls
#print axioms Measureman.inverseFourier_weighted_schwartz_limits
#print axioms Measureman.exists_physical_schwartz_approximation
#print axioms Measureman.euclidean_fourier_product_of_bessel

#print axioms Measureman.heat_derivative_multiplier_le
#print axioms Measureman.memLp_heat_of_fourier_divergence
#print axioms Measureman.inverseSqrt_heatKernel_timeIntegral
#print axioms Measureman.heatDuhamel_norm_le
#print axioms Measureman.tendsto_heat_L2
#print axioms Measureman.memLp_heat_multiplier
#print axioms Measureman.exists_continuous_heat_L2
#print axioms Measureman.memLp_euclideanLeray
#print axioms Measureman.memLp_heat_of_projected_fourier_divergence
#print axioms Measureman.memLp_heat_quadratic_fourier_divergence
#print axioms Measureman.memLp_heat_bilinear_fourier_divergence
#print axioms Measureman.eLpNorm_heat_bilinear_fourier_divergence_le
#print axioms Measureman.memLp_one_of_weighted_L2
#print axioms Measureman.memLp_polynomialWeight_inv
#print axioms Measureman.eLpNorm_heat_bilinear_of_weighted_L2
#print axioms Measureman.existsUnique_mild_fixedPoint
#print axioms Measureman.continuousOn_duhamel_timeIntegral
#print axioms Measureman.continuousOn_bilinear_heatDuhamel
#print axioms Measureman.heat_derivative_multiplier_time_lipschitz
#print axioms Measureman.eLpNorm_heat_projected_divergence_sub_le
#print axioms Measureman.euclideanFourierDivergence_congr
#print axioms Measureman.existsUnique_heat_bilinear_L2
#print axioms Measureman.integrable_euclideanFourierDivergence_fiber
#print axioms Measureman.euclideanFourierDivergence_add_left
#print axioms Measureman.euclideanFourierDivergence_smul_right
#print axioms Measureman.euclideanFourierDivergence_add_right
#print axioms Measureman.euclideanFourierDivergence_smul_left
#print axioms Measureman.exists_heat_bilinearCLM
#print axioms Measureman.exists_continuous_heat_bilinearCLM
#print axioms Measureman.exists_heatDuhamelCLM
#print axioms Measureman.exists_euclidean_mild_solution
#print axioms Measureman.heatL2_add_time
#print axioms Measureman.heatL2CLM_apply
#print axioms Measureman.heatL2_comp_of_fourierSymbol
#print axioms Measureman.mild_restart_identity
#print axioms Measureman.eq_mild_paths_of_short_interval
#print axioms Measureman.eqOn_restart_mild_paths
#print axioms Measureman.mild_join_identity
#print axioms Measureman.norm_euclideanFourierDivergence_le_L2
#print axioms Measureman.norm_projectedFourierDivergence_div_frequency_le
#print axioms Measureman.integrable_schwartz_inverse_fourier_mass
#print axioms Measureman.integral_L1_ae_eq_integral_fiber
#print axioms Measureman.finiteMeasure_L2_to_L1_ae_eq
#print axioms Measureman.integral_L2_ae_eq_integral_fiber
#print axioms Measureman.lintegral_uncurry_simple_L2_sq
#print axioms Measureman.exists_measurable_limit_selector
#print axioms Measureman.exists_simpleFunc_dist_lt_of_isCompact
#print axioms Measureman.exists_measurable_L2_path_rep
#print axioms Measureman.integral_L2_ae_eq_integral_fiber_of_stronglyMeasurable
#print axioms Measureman.measurable_euclideanFourierDivergence_path
#print axioms Measureman.measurable_euclideanLeray
#print axioms Measureman.exists_euclidean_mild_frequency_rep

#print axioms Measureman.norm_projectedFourierDivergence_le_convolution
#print axioms Measureman.euclidean_inverseNorm_energy
#print axioms Measureman.exists_euclidean_mild_energy_rep
#print axioms Measureman.exists_lipschitz_L2_to_L1_multiplier
#print axioms Measureman.continuous_euclidean_fourier_masses
#print axioms Measureman.euclidean_inverseMass_interpolation
#print axioms Measureman.euclidean_fourier_mass_budget
#print axioms Measureman.exists_euclidean_mild_budget_rep
#print axioms Measureman.euclidean_weighted_energy
#print axioms Measureman.exists_euclidean_mild_energy_pair
#print axioms Measureman.weighted_energy_eq_state_norm
#print axioms Measureman.exists_euclidean_mild_restart_bound
#print axioms Measureman.exists_uniform_euclidean_mild_solution
#print axioms Measureman.euclidean_mild_uniform_restart
#print axioms Measureman.exists_joined_mild_path
#print axioms Measureman.intervalIntegrable_heatDuhamel_path
#print axioms Measureman.exists_global_path_of_uniform_extension
#print axioms Measureman.exists_global_euclidean_mild_solution
#print axioms Measureman.contDiff_inverse_weighted_state
#print axioms Measureman.exists_weighted_schwartz_initial
#print axioms Measureman.exists_global_schwartz_mild_solution
#print axioms Measureman.exists_lower_fourier_weight
#print axioms Measureman.lower_fourier_weight_unweight
#print axioms Measureman.lower_fourier_weight_kernel
#print axioms Measureman.map_global_mild_path
#print axioms Measureman.eqOn_global_mild_paths
#print axioms Measureman.exists_spatially_smooth_global_mild_solution
#print axioms Measureman.continuous_inverse_weighted_path
#print axioms Measureman.exists_continuous_spatially_smooth_global_mild_solution

#print axioms Measureman.continuous_projected_mode_forcing
#print axioms Measureman.exists_classical_fourier_modes
#print axioms Measureman.global_mild_path_has_classical_fourier_modes
#print axioms Measureman.exists_global_schwartz_fourier_mode_solution
#print axioms Measureman.weighted_projected_mode_bound
#print axioms Measureman.heat_mode_derivative_norm_le
#print axioms Measureman.hasDerivAt_inverse_projected_mode_path
#print axioms Measureman.exists_global_schwartz_physical_time_derivative
#print axioms Measureman.laplacian_inverse_fourier
#print axioms Measureman.exists_global_projected_physical_evolution
#print axioms Measureman.directional_product_inverse_convolution
#print axioms Measureman.inverse_fourier_divergence_eq_flux_derivatives
#print axioms Measureman.exists_global_euclidean_coordinate_flux
#print axioms Measureman.inverse_leray_pressure_gradient
#print axioms Measureman.transverse_fourier_of_divergence_free
#print axioms Measureman.divergence_inverse_fourier_eq_zero
#print axioms Measureman.exists_global_complex_velocity_pressure
#print axioms Measureman.global_mild_hermitian_symmetry
#print axioms Measureman.exists_global_velocity_pressure_preserving_reality
#print axioms Measureman.exists_global_real_velocity_pressure

#print axioms Measureman.exists_inverse_spatial_derivative_operator
#print axioms Measureman.exists_global_real_velocity_pressure_with_joint_derivatives

#print axioms Measureman.inverse_smooth_of_dominated_moments
#print axioms Measureman.inverse_pressure_smooth_of_weighted_paths
#print axioms Measureman.exists_global_real_velocity_pressure_with_smooth_spatial_fields

#print axioms Measureman.smooth_weighted_paths_of_projected_mode_ode
#print axioms Measureman.smooth_pressure_lifts_of_smooth_velocity_lifts
#print axioms Measureman.exists_global_real_velocity_pressure_with_smooth_derivative_paths

#print axioms Measureman.contDiffOn_inverse_of_smooth_weighted_lifts
#print axioms Measureman.exists_global_smooth_euclidean_solution

#print axioms Measureman.exists_global_controlled_smooth_euclidean_solution
