import Mo152672.Spine.S07b_ProbabilityMollifier
import Mo152672.Spine.S08_ConvolutionSmoothness
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The probability average is exactly the raw convolution error.
No replacement of the weak derivative test representatives is needed. -/
namespace OMA.S_mo_152672.Spine
open MeasureTheory ContinuousLinearMap Set Filter
open scoped ENNReal Convolution Topology

variable {d : ℕ}

noncomputable def moBumpConv (g : Euc d → ℝ) (n : ℕ) : Euc d → ℝ :=
  g ⋆[lsmul ℝ ℝ, (volume : Measure (Euc d))] ((sobolevBump (d := d) n).normed volume)

theorem mo_probability_average_eq_convolution (g : Euc d → ℝ)
    (hg : LocallyIntegrable g volume) (n : ℕ) (x : Euc d) :
    (∫ t, g (x-t)-g x ∂sobolevBumpProbability d n) = moBumpConv g n x - g x := by
  let ρ := (sobolevBump (d := d) n).normed volume
  have hc : HasCompactSupport ρ := (sobolevBump (d := d) n).hasCompactSupport_normed
  have hcont : Continuous ρ := (sobolevBump (d := d) n).continuous_normed
  have hnon (t : Euc d) : 0 ≤ ρ t := (sobolevBump (d := d) n).nonneg_normed t
  have hi : Integrable ρ volume := (sobolevBump (d := d) n).integrable_normed
  have hm : (∫ t, ρ t ∂volume) = 1 := (sobolevBump (d := d) n).integral_normed
  have hprod : Integrable (fun z => g z * ρ (x-z)) volume :=
    hc.convolutionExists_right (L := lsmul ℝ ℝ) hg hcont x
  have hprod' : Integrable (fun t => g (x-t) * ρ t) volume := by
    simpa only [sub_sub_cancel] using hprod.comp_sub_left x
  have hconst : Integrable (fun t => g x * ρ t) volume := hi.const_mul (g x)
  have he : (∫ t, (g (x-t)-g x) ∂sobolevBumpProbability d n) =
      ∫ t, (g (x-t)-g x) * ρ t ∂volume := by
    change (∫ t, (g (x-t)-g x) ∂(volume.withDensity (fun t => ENNReal.ofReal (ρ t)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hcont.measurable.ennreal_ofReal
      (Eventually.of_forall (fun t => ENNReal.ofReal_lt_top)) ]
    apply integral_congr_ae
    filter_upwards with t
    rw [ENNReal.toReal_ofReal (hnon t), smul_eq_mul, mul_comm]
  have hchange : (∫ t, g (x-t) * ρ t ∂volume) =
      ∫ z, g z * ρ (x-z) ∂volume := by
    simpa only [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun z => g z * ρ (x-z)) volume x)
  rw [he]
  simp_rw [sub_mul]
  rw [integral_sub hprod' hconst, hchange, integral_const_mul, hm, mul_one]
  rfl

theorem mo_bump_convolution_error_tendsto_measurable {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (g : Euc d → ℝ) (hg : MemLp g p volume)
    (hgm : Measurable g) (hgl : LocallyIntegrable g volume) :
    Tendsto (fun n => eLpNorm (fun x => moBumpConv g n x - g x) p volume)
      atTop (𝓝 0) := by
  apply (mo_normalized_bump_difference_tendsto hp hpt g hg hgm).congr'
  exact Eventually.of_forall fun n => by
    apply congrArg (fun h => eLpNorm h p volume)
    funext x
    exact mo_probability_average_eq_convolution g hgl n x

theorem mo_bump_convolution_congr_ae {f g : Euc d → ℝ}
    (h : f =ᵐ[volume] g) (n : ℕ) (x : Euc d) :
    moBumpConv f n x = moBumpConv g n x := by
  unfold moBumpConv
  rw [convolution_def, convolution_def]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [hz]

theorem mo_bump_convolution_error_tendsto {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (g : Euc d → ℝ) (hg : MemLp g p volume)
    (hgl : LocallyIntegrable g volume) :
    Tendsto (fun n => eLpNorm (fun x => moBumpConv g n x - g x) p volume)
      atTop (𝓝 0) := by
  let g' := hg.aemeasurable.mk g
  have he : g =ᵐ[volume] g' := hg.aemeasurable.ae_eq_mk
  have hg' : MemLp g' p volume := (memLp_congr_ae he).mp hg
  have hl' : LocallyIntegrable g' volume := hgl.congr he
  apply (mo_bump_convolution_error_tendsto_measurable hp hpt g' hg'
    hg.aemeasurable.measurable_mk hl').congr'
  exact Eventually.of_forall fun n => by
    apply eLpNorm_congr_ae
    filter_upwards [he] with x hx
    rw [mo_bump_convolution_congr_ae he n x, hx]

#print axioms mo_probability_average_eq_convolution
#print axioms mo_bump_convolution_congr_ae
#print axioms mo_bump_convolution_error_tendsto
end OMA.S_mo_152672.Spine
