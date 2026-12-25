import NOWHERE_DENSE_SPECTRAL_SET.GreenfeldLevCX
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space

/-! D1Transfer.fourierInv_ae_eq_L2_of_integrable is the source donor
for the forward transform analogue. The actual scalar L2 energy
is then attached to measurable indicators, not a velocity field. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory Set Filter Real VectorFourier
open scoped ENNReal BigOperators Topology ContDiff FourierTransform SchwartzMap ComplexInnerProductSpace

abbrev Y (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem NDS_GL_forward_ae_eq_L2_of_integrable {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (Y d))) (hf : Integrable (f : Y d → ℂ)) :
    𝓕 (f : Y d → ℂ) =ᵐ[volume]
      ((𝓕 f : Lp ℂ 2 (volume : Measure (Y d))) : Y d → ℂ) := by
  let L : Y d →ₗ[ℝ] Y d →ₗ[ℝ] ℝ := innerₗ (Y d)
  have hc : Continuous (fun p : Y d × Y d => L p.1 p.2) := by
    change Continuous (fun p : Y d × Y d => inner ℝ p.1 p.2)
    fun_prop
  have hcont : Continuous (𝓕 (f : Y d → ℂ)) :=
    fourierIntegral_continuous continuous_fourierChar hc hf
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num))
  intro g hgs hgc
  let G : 𝓢(Y d, ℂ) :=
    (hgc.comp_left (show Complex.ofRealCLM 0 = 0 from map_zero _)).toSchwartzMap
      (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) from Complex.ofRealCLM.contDiff.comp hgs)
  have hsym (x : Y d) :
      fourierIntegral 𝐞 volume L.flip (G : Y d → ℂ) x =
        𝓕 (G : Y d → ℂ) x := by
    unfold VectorFourier.fourierIntegral
    rw [fourier_eq]
    apply integral_congr_ae
    filter_upwards with y
    change 𝐞 (-inner ℝ x y) • G y = 𝐞 (-inner ℝ y x) • G y
    rw [real_inner_comm x y]
  have hpair := integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) continuous_fourierChar hc hf (G.integrable (μ := volume))
  change (∫ x, (𝓕 (f : Y d → ℂ) x) * G x) =
    ∫ x, f x * fourierIntegral 𝐞 volume L.flip (G : Y d → ℂ) x at hpair
  simp_rw [hsym] at hpair
  have hdist := congrArg (fun T : 𝓢'(Y d, ℂ) => T G)
    (Lp.fourier_toTemperedDistribution_eq f)
  change (𝓕 (f : 𝓢'(Y d, ℂ))) G =
    Lp.toTemperedDistribution (𝓕 f : Lp ℂ 2 (volume : Measure (Y d))) G at hdist
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at hdist
  simp only [SchwartzMap.fourier_coe, smul_eq_mul] at hdist
  change (∫ x, G x * 𝓕 (f : Y d → ℂ) x) =
    ∫ x, G x * (𝓕 f : Lp ℂ 2 _) x
  simpa only [mul_comm] using hpair.trans (by simpa only [mul_comm] using hdist)

theorem NDS_GL_real_energy_of_L2 {d : ℕ}
    (v : Lp ℂ 2 (volume : Measure (Y d))) :
    Integrable (fun x => ‖v x‖^2) volume ∧
      (∫ x, ‖v x‖^2) = ‖v‖^2 := by
  refine ⟨(memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp
    (Lp.memLp v),?_⟩
  simp_rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ]
  rw [integral_re (L2.integrable_inner v v),← L2.inner_def]

theorem NDS_GL_euclidean_indicator_energy {d : ℕ} (S : Set (Y d))
    (hm : MeasurableSet S) (hf : volume S ≠ ⊤) :
    Integrable (fun t => ‖𝓕 (S.indicator (fun _ => (1 : ℂ))) t‖^2) volume ∧
      (∫ t, ‖𝓕 (S.indicator (fun _ => (1 : ℂ))) t‖^2) = volume.real S := by
  let w : Lp ℂ 2 (volume : Measure (Y d)) := indicatorConstLp 2 hm hf 1
  have hw : (w : Y d → ℂ) =ᵐ[volume] S.indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hi : Integrable (S.indicator (fun _ => (1 : ℂ))) volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  have hwint : Integrable (w : Y d → ℂ) volume := hi.congr hw.symm
  have hfour : 𝓕 (S.indicator (fun _ => (1 : ℂ))) =ᵐ[volume]
      ((𝓕 w : Lp ℂ 2 (volume : Measure (Y d))) : Y d → ℂ) := by
    filter_upwards [NDS_GL_forward_ae_eq_L2_of_integrable w hwint] with t ht
    exact (fourier_congr_ae hw.symm t).trans ht
  have hsq : (fun t => ‖𝓕 (S.indicator (fun _ => (1 : ℂ))) t‖^2) =ᵐ[volume]
      (fun t => ‖(𝓕 w : Lp ℂ 2 (volume : Measure (Y d))) t‖^2) :=
    hfour.mono (fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
  obtain ⟨hif,hEf⟩ := NDS_GL_real_energy_of_L2 (𝓕 w)
  have hEw : ‖w‖^2 = volume.real S := by
    rw [← (NDS_GL_real_energy_of_L2 w).2,← integral_indicator_one hm]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx]
    by_cases h : x ∈ S <;> simp [h]
  refine ⟨hif.congr hsq.symm,?_⟩
  rw [integral_congr_ae hsq,hEf,Lp.norm_fourier_eq,hEw]

/-- Actual measure-preserving coordinate equivalence. -/
def GL_euclideanEquiv (d : ℕ) : X d ≃ᵐ Y d :=
  MeasurableEquiv.toLp 2 (Fin d → ℝ)

theorem NDS_GL_euclidean_volume_preserving (d : ℕ) :
    MeasurePreserving (GL_euclideanEquiv d) volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm

theorem NDS_GL_euclidean_phase {d : ℕ} (x t : X d) :
    Complex.exp ((↑(-2 * Real.pi * inner ℝ (GL_euclideanEquiv d x)
      (GL_euclideanEquiv d t)) : ℂ) * Complex.I) = exponentialCharacter (-t) x := by
  have hd : inner ℝ (GL_euclideanEquiv d x) (GL_euclideanEquiv d t) =
      ∑ i, t i*x i := by
    change inner ℝ (WithLp.toLp 2 x : Y d) (WithLp.toLp 2 t : Y d) = _
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct]
  have hs : (∑ i, (-t) i*x i) = -(∑ i, t i*x i) := by
    simp [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  rw [hd,exponentialCharacter,hs]
  congr 1
  push_cast
  ring

/-- Scalar Fourier transform of the actual transported Lebesgue indicator. -/
theorem NDS_GL_fourier_coordinate {d : ℕ} (A : Set (X d))
    (hA : MeasurableSet A) (t : X d) :
    𝓕 (((GL_euclideanEquiv d).symm ⁻¹' A).indicator (fun _ => (1 : ℂ)))
      (GL_euclideanEquiv d t) = literatureFourier (volume.restrict A) t := by
  let e := GL_euclideanEquiv d
  let S := e.symm ⁻¹' A
  change 𝓕 (S.indicator (fun _ => (1 : ℂ))) (e t) = _
  rw [fourier_eq',literatureFourier,← integral_indicator hA]
  rw [← (NDS_GL_euclidean_volume_preserving d).integral_comp'
    (fun y : Y d => Complex.exp ((↑(-2 * Real.pi * inner ℝ y (e t)) : ℂ) *
      Complex.I) • S.indicator (fun _ => (1 : ℂ)) y)]
  apply integral_congr_ae
  filter_upwards [] with x
  change Complex.exp ((↑(-2 * Real.pi * inner ℝ (e x) (e t)) : ℂ) *
    Complex.I) • S.indicator (fun _ => (1 : ℂ)) (e x) =
    A.indicator (exponentialCharacter (-t)) x
  rw [NDS_GL_euclidean_phase x t]
  have hm : e x ∈ S ↔ x ∈ A := by simp [S]
  by_cases hx : x ∈ A
  · rw [indicator_of_mem (hm.mpr hx),indicator_of_mem hx]
    simp
  · rw [indicator_of_notMem (fun hy => hx (hm.mp hy)),indicator_of_notMem hx]
    simp

#print axioms NDS_GL_forward_ae_eq_L2_of_integrable
#print axioms NDS_GL_real_energy_of_L2
#print axioms NDS_GL_euclidean_indicator_energy
#print axioms NDS_GL_euclidean_volume_preserving
#print axioms NDS_GL_euclidean_phase
#print axioms NDS_GL_fourier_coordinate

end NowhereDenseSpectralNative
