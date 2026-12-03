import XRegular.QFAH1Window
import QFASafeH1Restart.FourierForcing
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Spectral representation of the physical mild solution on its restart interval. -/
namespace AttackOnStokes.QFAEquivalence3

open Filter MeasureTheory Set FourierTransform MethbokeAddon.QuasiFeffermanA
open QFA.Representation QFA.Endpoints.Representation
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open scoped FourierTransform ENNReal Interval

/-- For jointly square-integrable representatives on finite time, taking the
Bochner integral in spatial L² agrees almost everywhere with integrating each fiber. -/
theorem coe_integral_L2_family {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [SigmaFinite ν]
    {F : X → Lp E 2 ν} {f : X × Y → E} (hF : Integrable F μ) (hf : MemLp f 2 (μ.prod ν))
    (hrep : ∀ᵐ t ∂μ, (fun y => f (t,y)) =ᵐ[ν] F t) :
    ⇑(∫ t, F t ∂μ) =ᵐ[ν] fun y => ∫ t, f (t,y) ∂μ := by
  let v := ∫ t, F t ∂μ
  have localInt (s : Set Y) (hs : ν s < ∞) : Integrable f (μ.prod (ν.restrict s)) := by
    let : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.mpr hs.ne
    exact (hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integrable (by norm_num)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s _ hs
    exact integrableOn_Lp_of_measure_ne_top v (by norm_num) hs.ne
  · intro s _ hs
    exact (localInt s hs).swap.integral_prod_left
  intro s hsm hs
  have hi := localInt s hs
  rw [← integral_integral_swap (f := fun t y => f (t,y)) hi]
  apply ext_inner_left ℝ
  intro c
  let p := indicatorConstLp 2 hsm hs.ne c
  let L : Lp E 2 ν →L[ℝ] ℝ := innerSL ℝ p
  have eval (g : Lp E 2 ν) : L g = inner ℝ c (∫ y in s, g y ∂ν) :=
    L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ hsm hs.ne c g
  rw [← eval, ← L.integral_comp_comm hF, ← integral_inner hi.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [hrep] with t ht
  rw [eval, integral_congr_ae (ae_restrict_of_ae ht)]

private noncomputable def velocitySpectrum : PhysicalH1Sigma →L[ℝ] ComplexL2 :=
  (((Lp.fourierTransformₗᵢ Space ComplexVector).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    complexifyL2LI.toContinuousLinearMap).comp
      ((PiLp.proj 2 (fun _ : Fin 4 => SpatialL2) 0).comp physicalH1SigmaGraph.toSubmodule.subtypeL)

private theorem spectrum_heat {ν r : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ r) (u : SpatialL2) :
    (𝓕 (complexifyL2 (realWholeSpaceHeat hν hr u)) : ComplexL2) =
      wholeSpaceHeatFourier hν hr (𝓕 (complexifyL2 u)) := by
  rw [complexify_realWholeSpaceHeat, wholeSpaceHeat, fourier_fourierInv_eq]

/-- At every positive time on the window, the spatial Fourier transform of
the Bochner Duhamel term has the literal pointwise frequency convolution
with the same projected physical convection forcing. -/
theorem restart_duhamel_fourier_ae {ν T t : ℝ} (hν : 0 < ν)
    (x : PhysicalRestartPath T) (ht : 0 < t) (htT : t ≤ T)
    {f : ℝ × Space → ComplexVector} (hm : Measurable f)
    (hf : MemLp f 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hrep : ∀ᵐ s ∂volume.restrict (Ioc 0 T), (fun ξ => f (s,ξ)) =ᵐ[volume]
      (𝓕 (complexifyL2 (LerayMultiplier.realLeray (restartConvection x x s))) : ComplexL2)) :
    ⇑(𝓕 (complexifyL2 ((restartDuhamel hν x t).val 0)) : ComplexL2) =ᵐ[volume]
      fun ξ => ∫ s in (0 : ℝ)..t, wholeSpaceHeatFactor ν (t-s) ξ • f (s,ξ) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  let c := restartConvection x x
  let g := fun r => projectedWholeSpaceHeatKernel hν r (c (t-r))
  let G := fun s => g (t-s)
  let K := fun z : ℝ × Space => wholeSpaceHeatFactor ν (t-z.1) z.2
  have inside : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl htT
  have openInside : Ioo (0 : ℝ) t ⊆ Ioc 0 T := fun _ h => inside ⟨h.1,h.2.le⟩
  have hg : IntervalIntegrable g volume 0 t :=
    (projectedWholeSpaceHeat_weighted_duhamel hν ht ((continuousOn_restartConvection x x).mono openInside)
      (fun r hr => norm_restartConvection_le x x (openInside hr))).1
  have hG : IntervalIntegrable G volume 0 t := by
    simpa only [sub_self, sub_zero] using (hg.comp_sub_left t (by exact enorm_ne_top)).symm
  have hchange : (∫ r in (0 : ℝ)..t, g r) = ∫ s, G s ∂μ := by
    rw [← intervalIntegral.integral_of_le ht.le]
    simp only [G, intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have hsmall : MemLp f 2 (μ.prod volume) :=
    hf.mono_measure (Measure.prod_mono (Measure.restrict_mono inside le_rfl) le_rfl)
  have htime : ∀ᵐ s ∂μ, s ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hit : ∀ᵐ z ∂μ.prod (volume : Measure Space), z.1 ∈ Ioc 0 t :=
    Measure.quasiMeasurePreserving_fst.ae htime
  have hk : Measurable K := by dsimp [K, wholeSpaceHeatFactor]; fun_prop
  have hmul : MemLp (fun z => K z • f z) 2 (μ.prod volume) := by
    apply hsmall.mono (hk.smul hm).aestronglyMeasurable
    filter_upwards [hit] with z hz
    change ‖K z • f z‖ ≤ ‖f z‖
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ K z from (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (wholeSpaceHeatFactor_le_one hν.le (sub_nonneg.mpr hz.2) z.2)
  have hGF : ∀ᵐ s ∂μ, (fun ξ => K (s,ξ) • f (s,ξ)) =ᵐ[volume] velocitySpectrum (G s) := by
    filter_upwards [htime, ae_restrict_of_ae_restrict_of_subset inside hrep,
      ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ t by rw [ae_iff]; simp)] with s hs hfs hne
    have hrs : 0 < t-s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    change (fun ξ => K (s,ξ) • f (s,ξ)) =ᵐ[volume]
      (𝓕 (complexifyL2 ((projectedWholeSpaceHeatKernel hν (t-s) (c (t-(t-s)))).val 0)) : ComplexL2)
    rw [sub_sub_cancel, projectedWholeSpaceHeatKernel_velocity hν hrs, spectrum_heat]
    refine EventuallyEq.trans ?_ (wholeSpaceHeatFourier_ae hν.le hrs.le _).symm
    filter_upwards [hfs] with ξ hξ
    rw [hξ]
  have h := coe_integral_L2_family (velocitySpectrum.integrable_comp hG.1) hmul hGF
  change ⇑(velocitySpectrum (∫ r in (0 : ℝ)..t, g r)) =ᵐ[volume] _
  rw [hchange, ← velocitySpectrum.integral_comp_comm hG.1]
  simpa only [intervalIntegral.integral_of_le ht.le] using h

set_option maxHeartbeats 1200000 in
/-- Each real component of the original mild Fourier velocity is a forced
heat mode. Its source is minus the Leray-projected convection. -/
theorem h1_mild_window_fourier_mode {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) {f : ℝ × Space → ComplexVector} (hm : Measurable f)
    (hf : MemLp f 2 ((volume.restrict (Ioc 0 w.duration)).prod volume))
    (hrep : ∀ᵐ s ∂volume.restrict (Ioc 0 w.duration), (fun ξ => f (s,ξ)) =ᵐ[volume]
      (𝓕 (complexifyL2 (LerayMultiplier.realLeray (restartConvection w.path w.path s))) : ComplexL2))
    (L : ComplexVector →L[ℝ] ℝ) (t : Icc (0 : ℝ) w.duration) (ht : 0 < t.val) :
    (fun ξ => L ((𝓕 (complexifyL2 ((w.path.val.1 t).val 0)) : ComplexL2) ξ)) =ᵐ[volume]
      fun ξ => forcedHeatMode (4 * Real.pi^2 * ν * ‖ξ‖^2)
        (L ((𝓕 (complexifyL2 (d.val 0)) : ComplexL2) ξ)) (fun s => -L (f (s,ξ))) t.val := by
  let a := (𝓕 (complexifyL2 (d.val 0)) : ComplexL2)
  let q := velocitySpectrum (restartDuhamel hν w.path t.val)
  have he := congrArg (fun y : PhysicalRestartPath w.duration => velocitySpectrum (y.val.1 t)) w.mild
  change velocitySpectrum (w.path.val.1 t) =
    velocitySpectrum ((freeHeatRestartPath hν w.duration d).val.1 t - restartDuhamel hν w.path t.val) at he
  rw [map_sub] at he
  have hefree : velocitySpectrum ((freeHeatRestartPath hν w.duration d).val.1 t) =
      wholeSpaceHeatFourier hν.le ht.le a := by
    change (𝓕 (complexifyL2 (realWholeSpaceHeat hν.le (le_max_right t.val 0) (d.val 0))) : ComplexL2) = _
    simp only [max_eq_left ht.le, spectrum_heat, a]
  rw [hefree] at he
  have hq := restart_duhamel_fourier_ae hν w.path ht t.property.2 hm hf hrep
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  change (fun ξ => L (velocitySpectrum (w.path.val.1 t) ξ)) =ᵐ[volume] _
  rw [he]
  filter_upwards [Lp.coeFn_sub (wholeSpaceHeatFourier hν.le ht.le a) q,
    wholeSpaceHeatFourier_ae hν.le ht.le a, hq, hsq.prod_left_ae] with ξ hsub hfree hduh hi
  have hmeas : AEStronglyMeasurable (fun s => f (s,ξ)) (volume.restrict (Ioc 0 w.duration)) := (hm.comp (measurable_id.prodMk (measurable_const (a := ξ)))).aestronglyMeasurable
  have hslice : MemLp (fun s => f (s,ξ)) 2 (volume.restrict (Ioc 0 w.duration)) :=
    (memLp_two_iff_integrable_sq_norm hmeas).2 hi
  have hfi : IntervalIntegrable (fun s => f (s,ξ)) volume 0 t.val :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2
      ((hslice.integrable (by norm_num)).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.property.2) le_rfl))
  have hkernel : IntervalIntegrable (fun s => wholeSpaceHeatFactor ν (t.val-s) ξ • f (s,ξ)) volume 0 t.val :=
    hfi.continuousOn_smul (by unfold wholeSpaceHeatFactor; fun_prop)
  change L ((wholeSpaceHeatFourier hν.le ht.le a - q) ξ) = _
  rw [hsub, Pi.sub_apply, hfree, map_sub, map_smul]
  change _ - L ((𝓕 (complexifyL2 ((restartDuhamel hν w.path t.val).val 0)) : ComplexL2) ξ) = _
  rw [hduh, ← L.intervalIntegral_comp_comm hkernel]
  simp only [forcedHeatMode, map_smul, smul_eq_mul, wholeSpaceHeatFactor_eq_mode,
    mul_neg, intervalIntegral.integral_neg, sub_eq_add_neg, a]

set_option maxHeartbeats 1500000 in
/-- The actual mild velocity has square-integrable second spatial derivatives
in Fourier variables, integrated over its entire local time interval. -/
theorem h1_mild_window_spectral_dissipation {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) :
    ∃ U : ℝ × Space → ComplexVector, Measurable U ∧
      (∀ t : Icc (0 : ℝ) w.duration, (fun ξ => U (t.val,ξ)) =ᵐ[volume]
        (𝓕 (complexifyL2 ((w.path.val.1 t).val 0)) : ComplexL2)) ∧
      Integrable (fun z : ℝ × Space => ‖z.2‖^4 * ‖U z‖^2)
        ((volume.restrict (Ioc 0 w.duration)).prod volume) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 w.duration)
  let A := (𝓕 (complexifyL2 (d.val 0)) : ComplexL2)
  let c := 4 * Real.pi^2 * ν
  let k := fun ξ : Space => c * ‖ξ‖^2
  have hc : 0 < c := by dsimp [c]; positivity
  have hk : Measurable k := by dsimp [k]; fun_prop
  have hkn (ξ : Space) : 0 ≤ k ξ := mul_nonneg hc.le (sq_nonneg _)
  let v := fun t => velocitySpectrum (w.path.val.1 (projIcc 0 w.duration w.duration_pos.le t))
  have hv : Continuous v := velocitySpectrum.continuous.comp (w.path.val.1.continuous.comp continuous_projIcc)
  obtain ⟨U, hU, hUv⟩ := exists_measurable_L2_family hv.stronglyMeasurable
  have trace (t : Icc (0 : ℝ) w.duration) : (fun ξ => U (t.val,ξ)) =ᵐ[volume]
      (𝓕 (complexifyL2 ((w.path.val.1 t).val 0)) : ComplexL2) := by
    change (fun ξ => U (t.val,ξ)) =ᵐ[volume] velocitySpectrum (w.path.val.1 t)
    simpa only [v, projIcc_of_mem w.duration_pos.le t.property] using hUv t.val
  obtain ⟨f, hm, hf, hrep⟩ := exists_restart_forcing_fourier w.path
  have coord (L : ComplexVector →L[ℝ] ℝ) :
      Integrable (fun z : ℝ × Space => k z.2 ^ 2 * (L (U z))^2) (μ.prod volume) := by
    let a := fun ξ : Space => L (A ξ)
    let src := fun z : Space × ℝ => -L (f (z.2,z.1))
    have ha : Measurable a := L.continuous.measurable.comp (Lp.stronglyMeasurable A).measurable
    have hm' : Measurable src := (L.continuous.measurable.comp (hm.comp measurable_swap)).neg
    have hsrc : MemLp src 2 (volume.prod μ) :=
      (L.comp_memLp' (hf.comp_measurePreserving (Measure.measurePreserving_swap (μ := volume) (ν := μ)))).neg
    have hweighted := H1Spectral.integrable_fourier_weighted (physicalH1Sigma_weakGradient d)
    have hi : Integrable (fun ξ => k ξ * (a ξ)^2) := by
      apply (hweighted.const_mul (c * ‖L‖^2)).mono' (hk.mul (ha.pow_const 2)).aestronglyMeasurable
      filter_upwards with ξ
      change ‖k ξ * a ξ ^ 2‖ ≤ (c * ‖L‖^2) * (‖ξ‖^2 * ‖A ξ‖^2)
      rw [Real.norm_of_nonneg (mul_nonneg (hkn _) (sq_nonneg _))]
      have h := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (A ξ)) 2
      rw [Real.norm_eq_abs, sq_abs, mul_pow] at h
      calc
        k ξ * a ξ ^ 2 ≤ k ξ * (‖L‖^2 * ‖A ξ‖^2) := mul_le_mul_of_nonneg_left h (hkn _)
        _ = _ := by dsimp [k]; ring
    let mode := fun z : Space × ℝ => forcedHeatMode (k z.1) (a z.1) (fun s => src (z.1,s)) z.2
    have hmode : Measurable mode := measurable_forcedHeatMode hk ha hm'
    have hbudget := forcedHeatMode_spectral_budget volume w.duration_pos.le k a src hk hkn ha hm' hi hsrc
    have hid : (fun z : ℝ × Space => mode z.swap) =ᵐ[μ.prod volume] fun z => L (U z) := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hmode.comp measurable_swap) (L.continuous.measurable.comp hU))).2
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := w.duration))] with t ht
      let t' : Icc (0 : ℝ) w.duration := ⟨t, ht.1.le, ht.2⟩
      filter_upwards [trace t', h1_mild_window_fourier_mode w hm hf hrep L t' ht.1] with ξ hU' hmode'
      exact hmode'.symm.trans (congrArg L hU'.symm)
    apply hbudget.2.1.swap.congr
    filter_upwards [hid] with z hz
    exact congrArg (fun q : ℝ => (k z.2)^2 * q^2) hz
  let b := stdOrthonormalBasis ℝ ComplexVector
  have hsum := integrable_finsetSum Finset.univ (fun i _ => coord (innerSL ℝ (b i)))
  have he (z : ℝ × Space) : ∑ i, (k z.2)^2 * (inner ℝ (b i) (U z))^2 = (k z.2)^2 * ‖U z‖^2 := by
    rw [← Finset.mul_sum, b.sum_sq_inner_right]
  have hfin : Integrable (fun z : ℝ × Space => k z.2 ^ 2 * ‖U z‖^2) (μ.prod volume) :=
    hsum.congr (Eventually.of_forall he)
  refine ⟨U, hU, trace, (hfin.const_mul (c^2)⁻¹).congr (Eventually.of_forall fun z => ?_)⟩
  change (c^2)⁻¹ * ((c * ‖z.2‖^2)^2 * ‖U z‖^2) = ‖z.2‖^4 * ‖U z‖^2
  field_simp [hc.ne']

end AttackOnStokes.QFAEquivalence3
