import Spine.Bridges.M10_4
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

namespace AttackOnStokes.Bridges.ClockHerglotz

open MeasureTheory InnerProductSpace Set Filter
open scoped InnerProductSpace ComplexConjugate Topology
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

noncomputable def direction (x : K) : K := ((‖x‖⁻¹ : ℝ) : ℂ) • x
noncomputable def projection (x : K) : K →L[ℂ] K := rankOne ℂ (direction x) (direction x)

omit [CompleteSpace K] in
theorem norm_projection_le (x : K) : ‖projection x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx,projection,direction]
  · simp [projection,direction,norm_rankOne,norm_smul,norm_ne_zero_iff.mpr hx]

omit [CompleteSpace K] in
theorem measurableProjection {u : ℝ → K} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => projection (u t)) := by
  have he : StronglyMeasurable (fun t => direction (u t)) :=
    (Complex.continuous_ofReal.comp_stronglyMeasurable hu.norm.measurable.inv.stronglyMeasurable).smul hu
  have h : Continuous (fun x : K => rankOne ℂ x x) :=
    (rankOne ℂ : K →L[ℂ] K →L⋆[ℂ] K →L[ℂ] K).flip.continuous.clm_apply continuous_id
  exact h.comp_stronglyMeasurable he

noncomputable def kernel (t : ℝ) (z : ℂ) : ℂ := ((t : ℂ) - z)⁻¹
theorem kernel_bound (t : ℝ) {z : ℂ} (hz : 0 < z.im) : ‖kernel t z‖ ≤ z.im⁻¹ := by
  have h := Complex.abs_im_le_norm ((t : ℂ)-z)
  simp only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hz] at h
  exact (norm_inv _).le.trans (inv_anti₀ hz h)
theorem kernel_im (t : ℝ) (z : ℂ) : (kernel t z).im = z.im / Complex.normSq ((t : ℂ)-z) := by
  simp [kernel,Complex.inv_im]
theorem kernel_measurable (z : ℂ) : StronglyMeasurable (fun t => kernel t z) :=
  (Complex.continuous_ofReal.measurable.sub measurable_const).inv.stronglyMeasurable

noncomputable def density (u : ℝ → K) (w : ℝ → ℝ) (t : ℝ) : K →L[ℂ] K := (w t : ℂ) • projection (u t)
noncomputable def transform (A : ℝ → K →L[ℂ] K) (μ : Measure ℝ) (z : ℂ) : K →L[ℂ] K :=
  ∫ t, kernel t z • A t ∂μ

omit [CompleteSpace K] in
theorem integrableDensity {μ : Measure ℝ} {w : ℝ → ℝ} {u : ℝ → K} (hw : Integrable w μ)
    (hu : StronglyMeasurable u) : Integrable (density u w) μ := by
  apply hw.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw.1).smul
    (measurableProjection hu).aestronglyMeasurable)
  filter_upwards with t
  change ‖(w t : ℂ) • projection (u t)‖ ≤ ‖w t‖
  rw [norm_smul,Complex.norm_real]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_projection_le (u t)) (norm_nonneg (w t))

omit [CompleteSpace K] in
theorem integrableKernel {μ : Measure ℝ} {A : ℝ → K →L[ℂ] K} (hA : Integrable A μ)
    {z : ℂ} (hz : 0 < z.im) : Integrable (fun t => kernel t z • A t) μ := by
  apply (hA.norm.const_mul z.im⁻¹).mono' ((kernel_measurable _).aestronglyMeasurable.smul hA.1)
  filter_upwards with t
  change ‖kernel t z • A t‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (kernel_bound t hz) (norm_nonneg _)

/-- Positivity is tested on all vectors in the complexified pivot, after
integrating the bounded operators in Bochner norm. -/
theorem quadratic_im_nonneg {μ : Measure ℝ} {w : ℝ → ℝ} {u : ℝ → K} (hw : Integrable w μ)
    (hn : ∀ t, 0 ≤ w t) (hu : StronglyMeasurable u) {z : ℂ} (hz : 0 < z.im) (x : K) :
    0 ≤ (⟪x,transform (density u w) μ z x⟫_ℂ).im := by
  let L : (K →L[ℂ] K) →L[ℝ] ℝ := Complex.imCLM.comp
    (((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ K x)).restrictScalars ℝ)
  change 0 ≤ L (∫ t, kernel t z • density u w t ∂μ)
  rw [← L.integral_comp_comm (integrableKernel (integrableDensity hw hu) hz)]
  apply integral_nonneg
  intro t
  change 0 ≤ (⟪x,(kernel t z • density u w t) x⟫_ℂ).im
  simp only [density,projection,smul_apply,rankOne_apply,inner_smul_right]
  rw [← inner_conj_symm x (direction (u t)),Complex.mul_conj,Complex.mul_im]
  simp [Complex.mul_im,kernel_im]
  exact mul_nonneg (div_nonneg hz.le (Complex.normSq_nonneg _)) (mul_nonneg (hn _) (Complex.normSq_nonneg _))

omit [CompleteSpace K] in
theorem transform_deriv {μ : Measure ℝ} {A : ℝ → K →L[ℂ] K} (hA : Integrable A μ)
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (transform A μ) (∫ t, (kernel t z)^2 • A t ∂μ) z := by
  let U := {x : ℂ | z.im / 2 < x.im}
  have hU : U ∈ 𝓝 z := Complex.continuous_im.continuousAt.eventually (lt_mem_nhds (show z.im / 2 < z.im by linarith))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := U) (bound := fun t => (z.im/2)⁻¹^2 * ‖A t‖) hU
    (.of_forall fun x => (kernel_measurable x).aestronglyMeasurable.smul hA.1)
    (integrableKernel hA hz) (((kernel_measurable z).measurable.pow_const 2).aestronglyMeasurable.smul hA.1) ?_
    (hA.norm.const_mul _) ?_).2
  · filter_upwards with t
    intro x hx
    change z.im / 2 < x.im at hx
    rw [norm_smul,norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((kernel_bound t (by linarith : 0 < x.im)).trans (inv_anti₀ (half_pos hz) hx.le)) 2) (norm_nonneg _)
  · filter_upwards with t
    intro x hx
    have ne : (t : ℂ)-x ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      change z.im / 2 < x.im at hx
      simp at this
      linarith
    have d := ((hasDerivAt_const x (t : ℂ)).sub (hasDerivAt_id x)).inv ne
    convert d.smul_const (A t) using 1 <;> simp [kernel,div_eq_mul_inv,inv_pow]

end AttackOnStokes.Bridges.ClockHerglotz
