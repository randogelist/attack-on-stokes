import Spine.Bridges.EuclideanHeat
import Spine.Bridges.M4_1R_Native
import Spine.Bridges.EuclideanRealOrder

namespace AttackOnStokes.Bridges.EuclideanHeat
open MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval Topology ContDiff Real SchwartzMap TemperedDistribution
noncomputable section
open EuclideanSobolev FourierTrace
variable {d : ℕ}



private abbrev unitInterval := volume.restrict (Icc (0:ℝ) 1)

private def spaceDerivative (f : Z d × ℝ → ℂ) (w : Z d × ℝ) : Z d →L[ℝ] ℂ :=
  (fderiv ℝ f w).comp (ContinuousLinearMap.inl ℝ (Z d) ℝ)

private theorem partial_continuous {f : Z d × ℝ → ℂ} (h : ContDiff ℝ ∞ f) : Continuous (spaceDerivative f) := by
  exact (h.continuous_fderiv (by simp)).clm_comp continuous_const

private theorem partial_derivative {f : Z d × ℝ → ℂ} (h : ContDiff ℝ ∞ f) (z : Z d) (r : ℝ) :
    HasFDerivAt (fun w : Z d => f (w,r)) (spaceDerivative f (z,r)) z := by
  have H := (hasFDerivAt_id z).prodMk (hasFDerivAt_const (𝕜:=ℝ) r z)
  exact (h.differentiable (by simp) (z,r)).hasFDerivAt.comp z H

private theorem integrated_derivative {f : Z d × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (z : Z d) :
    HasFDerivAt (fun w => ∫ r, f (w,r) ∂unitInterval) (∫ r, spaceDerivative f (z,r) ∂unitInterval) z ∧
    Integrable (fun r => spaceDerivative f (z,r)) unitInterval := by
  have hD := partial_continuous hf
  have hc : IsCompact (Metric.closedBall z 1 ×ˢ Icc (0:ℝ) 1) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hD.continuousOn
  have hmeas (w : Z d) := hf.continuous.comp (continuous_const.prodMk (continuous_id : Continuous (id : ℝ → ℝ)) : Continuous (fun r : ℝ => (w,r)))
  have hmeasD (w : Z d) := hD.comp (continuous_const.prodMk (continuous_id : Continuous (id : ℝ → ℝ)) : Continuous (fun r : ℝ => (w,r)))
  refine ⟨?_,(hmeasD z).continuousOn.integrableOn_compact isCompact_Icc⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=Metric.closedBall z 1) (bound:=fun _ : ℝ => B) (Metric.closedBall_mem_nhds z (by norm_num))
  · exact .of_forall fun w => (hmeas w).aestronglyMeasurable
  · exact (hmeas z).continuousOn.integrableOn_compact isCompact_Icc
  · exact (hmeasD z).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc (0:ℝ) 1) measurableSet_Icc] with r hr w hw
    exact hB (w,r) ⟨hw,hr⟩
  · exact integrable_const _
  · exact .of_forall fun r w _ => partial_derivative hf _ _

/-- Smooth dependence on the spacetime endpoint for an integral over the fixed unit interval. -/
theorem compact_parameter_smooth (f : Z d × ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun w => ∫ r, f (w,r) ∂unitInterval) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    change ContDiff ℝ 0 _
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun w => (integrated_derivative hf w).1.continuousAt)
  | succ n ih =>
    change ContDiff ℝ ((n : ℕ∞ω)+1) _
    apply contDiff_succ_iff_fderiv_apply.mpr
    refine ⟨fun z => (integrated_derivative hf z).1.differentiableAt,by simp,fun y => ?_⟩
    have H := ih (fun w : Z d × ℝ => (fderiv ℝ f w) (y,0)) ((contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const)
    have E : (fun z => (fderiv ℝ (fun w => ∫ r, f (w,r) ∂unitInterval) z) y) = (fun z => ∫ r, fderiv ℝ f (z,r) (y,0) ∂unitInterval) := by
      funext z
      obtain ⟨hd,hi⟩ := integrated_derivative hf z
      rw [hd.fderiv,ContinuousLinearMap.integral_apply hi]
      rfl
    rw [E]; exact H

def forcedExtension (ν : ℝ) (g : ℝ → ℝ) (b : Space d → ℂ) (z : Z d) : ℂ :=
  z.1 • ∫ r in Icc (0:ℝ) 1, (g (z.1*r)) • heatExtension ν b (z.1*(1-r),z.2)

theorem forcedExtension_smooth (ν : ℝ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (b : Space d → ℂ) (hb : Moments b) :
    ContDiff ℝ ∞ (forcedExtension ν g b) := by
  apply contDiff_fst.smul
  apply compact_parameter_smooth (f:=fun w : Z d × ℝ => g (w.1.1*w.2) • heatExtension ν b (w.1.1*(1-w.2),w.1.2))
  apply (hg.comp (by fun_prop)).smul
  exact (heatExtension_smooth ν b hb).comp (by fun_prop)

theorem forced_forward (ν : ℝ) (hν : 0 ≤ ν) (g : ℝ → ℝ) (b : Space d → ℂ) (t : ℝ) (ht : 0 ≤ t) (x : Space d) :
    forcedExtension ν g b (t,x) = ∫ r in 0..t, g r • heatIntegral ν b (t-r,x) := by
  let f := fun r => g r • heatIntegral ν b (t-r,x)
  have he : (∫ r in Icc (0:ℝ) 1, g (t*r) • heatExtension ν b (t*(1-r),x)) = ∫ r in 0..1, f (t*r) := by
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    dsimp only [f]
    rw [← heatExtension_forward ν hν b (t*(1-r),x) (mul_nonneg ht (sub_nonneg.mpr hr.2))]
    exact congrArg (fun q : ℝ => g (t*r) • heatIntegral ν b (q,x)) (by ring)
  change t • _ = ∫ r in 0..t, f r
  rw [he,intervalIntegral.smul_integral_comp_mul_left]; simp

abbrev spaceH (d : ℕ) := EuclideanGraph.H d
def component (i : Fin d) : spaceH d →L[ℝ] Scalar d :=
  (((EuclideanSpace.proj i : FourierTrace.Velocity d →L[ℂ] ℂ).restrictScalars ℝ).compLpL 2 volume).comp (solenoidal (euclidean d)).subtypeL

theorem component_ae (i : Fin d) (v : spaceH d) : (component i v : Space d → ℂ) =ᵐ[volume] fun k => v.1 k i :=
  ((EuclideanSpace.proj i : FourierTrace.Velocity d →L[ℂ] ℂ).restrictScalars ℝ).coeFn_compLpL v.1

def readTest (s : ℝ) (i : Fin d) (φ : 𝓢(Space d,ℂ)) : spaceH d →L[ℝ] ℂ :=
  (((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) (F:=ℂ) φ).comp
    ((fourierInvCLM ℂ (𝓢'(Space d,ℂ))).comp ((multiply (-s)).comp (Lp.toTemperedDistributionCLM ℂ volume 2)))).restrictScalars ℝ).comp (component i)

theorem readTest_integral (s : ℝ) (i : Fin d) (φ : 𝓢(Space d,ℂ)) (v : spaceH d) :
    readTest s i φ v = ∫ k, (𝓕⁻ φ) k * raw s (component i v) k := by
  change (multiply (-s) (dist (component i v))) (𝓕⁻ φ) = _
  simp only [multiply,TemperedDistribution.smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae; filter_upwards with k
  simp [symbol_growth,raw,smul_eq_mul,mul_left_comm,mul_assoc]
def damp (ν t : ℝ) (k : Space d) : ℝ := Real.exp (-(ν*(2*π)^2*‖k‖^2)*t)

theorem damp_le (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 ≤ t) (k : Space d) : damp ν t k ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  apply mul_nonpos_of_nonpos_of_nonneg _ ht
  exact neg_nonpos.mpr (by positivity)

theorem damped_integrable (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 ≤ t) {b : Space d → ℂ} (hb : Integrable b) :
    Integrable (fun k => (damp ν t k : ℂ) * b k) := by
  apply hb.norm.mono' ((Complex.continuous_ofReal.comp (show Continuous (damp (d:=d) ν t) by unfold damp; fun_prop)).aestronglyMeasurable.mul hb.1)
  filter_upwards with k
  change ‖(damp ν t k : ℂ) * b k‖ ≤ ‖b k‖
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ damp ν t k from (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (norm_nonneg _) (damp_le ν t hν ht k)

theorem inverse_damped (ν t : ℝ) (b : Space d → ℂ) (x : Space d) :
    𝓕⁻ (fun k => (damp ν t k : ℂ) * b k) x = heatIntegral ν b (t,x) := by
  rw [Real.fourierInv_eq']
  apply integral_congr_ae; filter_upwards with k
  simp only [damp,smul_eq_mul] at *
  rw [mul_comm _ Complex.I]; ring

theorem heat_pairing (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 ≤ t) {b : Space d → ℂ} (hb : Integrable b) (φ : 𝓢(Space d,ℂ)) :
    (∫ k, (𝓕⁻ φ) k * ((damp ν t k : ℂ) * b k)) = ∫ x, φ x * heatIntegral ν b (t,x) := by
  simpa only [smul_eq_mul,inverse_damped] using inverse_pairing (damped_integrable ν t hν ht hb) φ

theorem raw_component (s : ℝ) (i : Fin d) (v : spaceH d) :
    raw s (component i v) =ᵐ[volume] fun k => coefficients (euclidean d) s v k i := by
  filter_upwards [component_ae i v] with k hk
  unfold raw; rw [hk]
  change ((weight k ^ (-s / 2) : ℝ) : ℂ) * v.1 k i = (weight k ^ (-s / 2) : ℝ) • v.1 k i
  rfl

theorem raw_lower (s : ℝ) (v : spaceH d) :
    coefficients (euclidean d) (s-1) (StokesSpectrum.J (euclidean d) v) =ᵐ[volume] coefficients (euclidean d) s v := by
  filter_upwards [multiplier_ae (euclidean d) (lower _) v] with k hk
  unfold coefficients; rw [hk,smul_smul]
  congr 1
  change weight k ^ (-(s-1)/2) * (Real.sqrt (weight k))⁻¹ = weight k ^ (-s/2)
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg (weight_pos k).le,← Real.rpow_add (weight_pos k)]
  congr 1; ring

theorem raw_heat (s ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 ≤ t) (v : spaceH d) :
    coefficients (euclidean d) s (StokesHeat.heat (euclidean d) true (ν*t) v) =ᵐ[volume]
      fun k => damp ν t k • coefficients (euclidean d) s v k := by
  filter_upwards [StokesHeat.physical (euclidean d) (b:=true) (mul_nonneg hν ht) v] with k hk
  unfold coefficients; rw [hk,smul_comm]
  have he : StokesSpectrum.wave (euclidean d) true k = 4*π^2*‖k‖^2 := by change 1 + _ - 1 = _; ring
  rw [he]; congr 2; ring

theorem read_heat (s ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 ≤ t) (i : Fin d) (φ : 𝓢(Space d,ℂ))
    (v : spaceH d) {b : Space d → ℂ} (hr : (fun k => coefficients (euclidean d) s v k i) =ᵐ[volume] b) (hb : Integrable b) :
    readTest s i φ (StokesHeat.heat (euclidean d) true (ν*t) v) = ∫ x, φ x * heatIntegral ν b (t,x) := by
  rw [readTest_integral,← heat_pairing ν t hν ht hb φ]
  apply integral_congr_ae
  filter_upwards [raw_component s i (StokesHeat.heat (euclidean d) true (ν*t) v),raw_heat s ν t hν ht v,hr] with k hc hh hk
  rw [hc,hh]; change _ * ((damp ν t k : ℝ) • coefficients (euclidean d) s v k i) = _
  rw [hk]; rfl

#print axioms forcedExtension_smooth
#print axioms forced_forward
#print axioms read_heat

end
end AttackOnStokes.Bridges.EuclideanHeat
