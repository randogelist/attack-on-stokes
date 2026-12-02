import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
open MeasureTheory
open scoped InnerProductSpace
namespace Mejor.Fourierman

/-- The two endpoint singularities in the weighted Fourier L¹ iteration
have exactly π mass on every positive time interval. -/
theorem fourierman_bilinear_time_kernel (t : ℝ) (ht : 0 < t) :
    IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2 : ℝ)) * (t - r) ^ (-(1 / 2 : ℝ))) volume 0 t ∧
    (∫ r in (0 : ℝ)..t, r ^ (-(1 / 2 : ℝ)) * (t - r) ^ (-(1 / 2 : ℝ))) = Real.pi := by
  let k (r : ℝ) := r ^ (-(1 / 2 : ℝ)) * (t - r) ^ (-(1 / 2 : ℝ))
  have hG : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
    simpa using (Complex.Gamma_ofReal (1 / 2)).trans (congrArg Complex.ofReal Real.Gamma_one_half_eq)
  have he : (∫ r in (0 : ℝ)..t, k r) = Real.pi := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    calc
      _ = ∫ r in (0 : ℝ)..t, (r : ℂ) ^ ((1 / 2 : ℂ) - 1) *
          ((t : ℂ) - (r : ℂ)) ^ ((1 / 2 : ℂ) - 1) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [Set.uIcc_of_le ht.le] at hr
        dsimp only [k]
        rw [Complex.ofReal_mul, Complex.ofReal_cpow hr.1, Complex.ofReal_cpow (sub_nonneg.mpr hr.2),
          Complex.ofReal_sub]
        push_cast
        norm_num
      _ = _ := by
        rw [Complex.betaIntegral_scaled _ _ ht,
          Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num), hG]
        norm_num
        exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  refine ⟨?_, he⟩
  change IntervalIntegrable k volume 0 t
  by_contra hn
  exact Real.pi_ne_zero (he.symm.trans (intervalIntegral.integral_undef hn))

/-- Heat compensates one derivative, uniformly over the frequency radius. -/
theorem fourierman_heat_derivative_bound {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Real.exp (-b * x ^ 2) * x ≤ (Real.sqrt b)⁻¹ := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have he : Real.sqrt b * x ≤ Real.exp (b * x ^ 2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h := sq_nonneg (Real.sqrt b * x - 1 / 2)
    nlinarith [show (Real.sqrt b * x) ^ 2 = b * x ^ 2 by rw [mul_pow, Real.sq_sqrt hb.le]]
  rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hs).mpr (by linarith)

section ProjectedConvolution

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {d : ℕ}

local notation "V" => EuclideanSpace ℂ (Fin d)

/-- Frequency form of heat followed by the projected convection term.
The real physical wavevector is embedded in V and includes the factor 2π. -/
noncomputable def fouriermanProjectedHeatConvolution (μ : Measure G) (wave : G → V)
    (b : ℝ) (f g : G → V) (x : G) : V :=
  ∫ y, Real.exp (-b * ‖wave x‖ ^ 2) •
    ((Complex.I * inner ℂ (wave x) (f y)) •
      (ℂ ∙ wave x)ᗮ.starProjection (g (x - y))) ∂μ

/-- The spatial bilinear bound on counting or Lebesgue frequency measure.
The statement controls the actual projected, differentiated convolution. -/
theorem fourierman_projected_heat_convolution_L1 [MeasurableSpace V] [BorelSpace V] (μ : Measure G) [SFinite μ]
    [μ.IsAddRightInvariant] (wave f g : G → V) (hw : Measurable wave)
    (hfm : Measurable f) (hgm : Measurable g) (hf : Integrable f μ) (hg : Integrable g μ)
    {b : ℝ} (hb : 0 < b) :
    Integrable (fouriermanProjectedHeatConvolution μ wave b f g) μ ∧
      (∫ x, ‖fouriermanProjectedHeatConvolution μ wave b f g x‖ ∂μ) ≤
        (Real.sqrt b)⁻¹ * ((∫ x, ‖f x‖ ∂μ) * ∫ x, ‖g x‖ ∂μ) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let A (x y : G) := Real.exp (-b * ‖wave x‖ ^ 2) •
    ((Complex.I * inner ℂ (wave x) (f y)) • (ℂ ∙ wave x)ᗮ.starProjection (g (x - y)))
  let H := convolution (fun y => ‖f y‖) (fun y => ‖g y‖) L μ
  have hH : Integrable H μ := hf.norm.integrable_convolution L hg.norm
  have hm : StronglyMeasurable (fun p : G × G => A p.1 p.2) := by
    dsimp only [A]
    simp_rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]
    apply Measurable.stronglyMeasurable
    fun_prop
  have hp (x y : G) : ‖A x y‖ ≤ (Real.sqrt b)⁻¹ * (‖f y‖ * ‖g (x - y)‖) := by
    have hP : ‖(ℂ ∙ wave x)ᗮ.starProjection (g (x - y))‖ ≤ ‖g (x - y)‖ :=
      by
        let S := (ℂ ∙ wave x)ᗮ
        exact (S.starProjection.le_opNorm _).trans ((mul_le_mul_of_nonneg_right S.starProjection_norm_le (norm_nonneg _)).trans_eq (one_mul _))
    dsimp only [A]
    rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (-b * ‖wave x‖ ^ 2) * ((‖wave x‖ * ‖f y‖) * ‖g (x - y)‖) := by
        gcongr
        exact norm_inner_le_norm _ _
      _ = (Real.exp (-b * ‖wave x‖ ^ 2) * ‖wave x‖) * (‖f y‖ * ‖g (x - y)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (fourierman_heat_derivative_bound hb _) (by positivity)
  have he : ∀ᵐ x ∂μ, ‖fouriermanProjectedHeatConvolution μ wave b f g x‖ ≤ (Real.sqrt b)⁻¹ * H x := by
    filter_upwards [(hf.norm.convolution_integrand L hg.norm).prod_right_ae] with x hx
    refine (norm_integral_le_integral_norm (A x)).trans ?_
    change Integrable (fun y => ‖f y‖ * ‖g (x - y)‖) μ at hx
    rw [show (Real.sqrt b)⁻¹ * H x = ∫ y, (Real.sqrt b)⁻¹ * (‖f y‖ * ‖g (x - y)‖) ∂μ from
      (integral_const_mul _ _).symm]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hx.const_mul _) (Filter.Eventually.of_forall (hp x))
  have hi := (hH.const_mul (Real.sqrt b)⁻¹).mono' hm.integral_prod_right'.aestronglyMeasurable he
  refine ⟨hi, (integral_mono_ae hi.norm (hH.const_mul _) he).trans_eq ?_⟩
  rw [integral_const_mul]
  exact congrArg ((Real.sqrt b)⁻¹ * ·) (integral_convolution L hf.norm hg.norm)


/-- The time integral of the actual projected Fourier convolution at a
positive restart time. -/
noncomputable def fouriermanDuhamel (μ : Measure G) (wave : G → V) (ν t : ℝ)
    (f g : ℝ × G → V) (x : G) : V :=
  ∫ r in Set.Ioo 0 t, fouriermanProjectedHeatConvolution μ wave (ν * (t - r))
    (fun y => f (r, y)) (fun y => g (r, y)) x

/-- Two inputs bounded by M r^(-1/4) and N r^(-1/4) give an L¹ output
bounded by π M N / sqrt(ν), uniformly in the chosen positive time. -/
theorem fourierman_duhamel_fourierL1 [MeasurableSpace V] [BorelSpace V] (μ : Measure G)
    [SFinite μ] [μ.IsAddRightInvariant] {wave : G → V} (hw : Measurable wave)
    {f g : ℝ × G → V} (hfm : Measurable f) (hgm : Measurable g)
    {ν t M N : ℝ} (hν : 0 < ν) (ht : 0 < t) (hM : 0 ≤ M)
    (hf : ∀ r ∈ Set.Ioo 0 t, Integrable (fun y => f (r, y)) μ ∧
      (∫ y, ‖f (r, y)‖ ∂μ) ≤ M * r ^ (-(1 / 4 : ℝ)))
    (hg : ∀ r ∈ Set.Ioo 0 t, Integrable (fun y => g (r, y)) μ ∧
      (∫ y, ‖g (r, y)‖ ∂μ) ≤ N * r ^ (-(1 / 4 : ℝ))) :
    Integrable (fouriermanDuhamel μ wave ν t f g) μ ∧
      (∫ x, ‖fouriermanDuhamel μ wave ν t f g x‖ ∂μ) ≤ (Real.sqrt ν)⁻¹ * M * N * Real.pi := by
  let τ := (volume : Measure ℝ).restrict (Set.Ioo 0 t)
  let A (p : ℝ × G) := fouriermanProjectedHeatConvolution μ wave (ν * (t - p.1))
    (fun y => f (p.1, y)) (fun y => g (p.1, y)) p.2
  let k (r : ℝ) := r ^ (-(1 / 2 : ℝ)) * (t - r) ^ (-(1 / 2 : ℝ))
  let C := (Real.sqrt ν)⁻¹ * M * N
  have hm : StronglyMeasurable A := by
    let B (z : (ℝ × G) × G) := Real.exp (-(ν * (t - z.1.1)) * ‖wave z.1.2‖ ^ 2) •
      ((Complex.I * inner ℂ (wave z.1.2) (f (z.1.1, z.2))) •
        (ℂ ∙ wave z.1.2)ᗮ.starProjection (g (z.1.1, z.1.2 - z.2)))
    apply StronglyMeasurable.integral_prod_right' (ν := μ) (f := B)
    dsimp only [B]
    apply Measurable.stronglyMeasurable
    simp_rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]
    fun_prop
  have hmem : ∀ᵐ r ∂τ, r ∈ Set.Ioo 0 t := ae_restrict_mem measurableSet_Ioo
  have hs (r : ℝ) (hr : r ∈ Set.Ioo 0 t) :
      Integrable (fun x => A (r, x)) μ ∧ (∫ x, ‖A (r, x)‖ ∂μ) ≤ C * k r := by
    have hgap := sub_pos.mpr hr.2
    obtain ⟨hi, hb⟩ := fourierman_projected_heat_convolution_L1 μ wave _ _ hw
      (hfm.comp (measurable_const.prodMk measurable_id)) (hgm.comp (measurable_const.prodMk measurable_id))
      (hf r hr).1 (hg r hr).1 (b := ν * (t - r)) (mul_pos hν hgap)
    refine ⟨hi, hb.trans ?_⟩
    calc
      _ ≤ (Real.sqrt (ν * (t - r)))⁻¹ *
          ((M * r ^ (-(1 / 4 : ℝ))) * (N * r ^ (-(1 / 4 : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (hf r hr).2 (hg r hr).2 (integral_nonneg (fun _ => norm_nonneg _))
          (mul_nonneg hM (Real.rpow_nonneg hr.1.le _))
      _ = C * k r := by
        have hsq : r ^ (-(1 / 4 : ℝ)) * r ^ (-(1 / 4 : ℝ)) = r ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hr.1]
          norm_num
        dsimp only [C, k]
        rw [← hsq, Real.sqrt_mul hν.le, mul_inv_rev, Real.rpow_neg hgap.le, ← Real.sqrt_eq_rpow]
        ring
  obtain ⟨hik, hek⟩ := fourierman_bilinear_time_kernel t ht
  have hki : Integrable k τ := by
    simpa only [IntegrableOn, k, τ, restrict_Ioo_eq_restrict_Ioc] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hik
  have hkint : (∫ r, k r ∂τ) = Real.pi := by
    simpa only [τ, k, restrict_Ioo_eq_restrict_Ioc, intervalIntegral.integral_of_le ht.le] using hek
  have hnorm : Integrable (fun r => ∫ x, ‖A (r, x)‖ ∂μ) τ := by
    apply (hki.const_mul C).mono' hm.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hmem] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hs r hr).2
  have hprod : Integrable A (τ.prod μ) := (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨hmem.mono (fun r hr => (hs r hr).1), hnorm⟩
  refine ⟨hprod.integral_prod_right, ?_⟩
  calc
    _ ≤ ∫ x, ∫ r, ‖A (r, x)‖ ∂τ ∂μ := integral_mono hprod.integral_prod_right.norm
      hprod.norm.integral_prod_right (fun x => norm_integral_le_integral_norm _)
    _ = ∫ r, ∫ x, ‖A (r, x)‖ ∂μ ∂τ := (integral_integral_swap hprod.norm).symm
    _ ≤ ∫ r, C * k r ∂τ := integral_mono_ae hnorm (hki.const_mul C)
      (hmem.mono (fun r hr => (hs r hr).2))
    _ = _ := by rw [integral_const_mul, hkint]

end ProjectedConvolution
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_projected_heat_convolution_L1
#print axioms Mejor.Fourierman.fourierman_duhamel_fourierL1
