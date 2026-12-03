import XRegular.QFAMildEnstrophy
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Strong time evolution of the exact Euclidean mild restart velocity. -/
namespace AttackOnStokes.QFAEquivalence3

open Filter MeasureTheory Set FourierTransform MethbokeAddon.QuasiFeffermanA
open QFA.Representation QFA.Endpoints.Representation
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open scoped FourierTransform ENNReal Interval

private theorem measurable_of_dist {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {f : X → Y} (h : ∀ y, Measurable (fun x => dist (f x) y)) : Measurable f := by
  apply measurable_of_isOpen
  intro V hV
  choose r hr inside using (fun x : V => Metric.isOpen_iff.1 hV x.val x.property)
  let balls := fun x : V => Metric.ball x.val (r x)
  obtain ⟨S, hS, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable balls (fun _ => Metric.isOpen_ball)
  have he : V = ⋃ x, balls x := by
    refine Subset.antisymm (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩, Metric.mem_ball_self (hr _)⟩) ?_
    exact iUnion_subset fun x => inside x
  rw [he, ← hcover, preimage_iUnion₂]
  exact MeasurableSet.biUnion hS (fun x _ => measurableSet_lt (h x.val) measurable_const)

private theorem measurable_spectral_norm {f : ℝ × Space → ComplexVector} (hm : Measurable f) :
    Measurable (fun t => eLpNorm (fun ξ => f (t,ξ)) 2 volume) := by
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  exact ((hm.enorm.pow_const _).lintegral_prod_right').pow_const _

/-- A measurable spacetime Fourier field in product L² gives a Bochner L²
family of spatial Fourier classes with the stated almost-everywhere slices. -/
theorem spectral_L2_family_of_product {μ : Measure ℝ} [SFinite μ]
    {f : ℝ × Space → ComplexVector} (hm : Measurable f) (hf : MemLp f 2 (μ.prod volume)) :
    ∃ B : ℝ → ComplexL2, MemLp B 2 μ ∧ ∀ᵐ t ∂μ, ⇑(B t) =ᵐ[volume] fun ξ => f (t,ξ) := by
  classical
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : MeasurableSpace ComplexL2 := borel _
  let : BorelSpace ComplexL2 := ⟨rfl⟩
  let good := fun t => MemLp (fun ξ => f (t,ξ)) 2 volume
  let B := fun t => if h : good t then h.toLp _ else 0
  have sm (t : ℝ) : AEStronglyMeasurable (fun ξ => f (t,ξ)) volume :=
    (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have mg : MeasurableSet {t | good t} := by
    have e : {t | good t} = {t | eLpNorm (fun ξ => f (t,ξ)) 2 volume < ∞} :=
      Set.ext fun t => ⟨fun h => h.2, fun h => ⟨sm t,h⟩⟩
    rw [e]
    exact measurableSet_lt (measurable_spectral_norm hm) measurable_const
  have mB : Measurable B := by
    apply measurable_of_dist
    intro g
    have md := (measurable_spectral_norm (hm.sub ((Lp.stronglyMeasurable g).measurable.comp measurable_snd))).ennreal_toReal
    have e (t : ℝ) : dist (B t) g =
        if good t then (eLpNorm (fun ξ => f (t,ξ) - g ξ) 2 volume).toReal else dist 0 g := by
      by_cases h : good t
      · simp only [B, dif_pos h, if_pos h, Lp.dist_def]
        exact congrArg ENNReal.toReal (eLpNorm_congr_ae (h.coeFn_toLp.sub (EventuallyEq.rfl)))
      · simp [B,h]
    simp_rw [e]
    exact md.ite mg measurable_const
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hrep : ∀ᵐ t ∂μ, ⇑(B t) =ᵐ[volume] fun ξ => f (t,ξ) := by
    filter_upwards [hsq.prod_right_ae] with t ht
    have h : good t := (memLp_two_iff_integrable_sq_norm (sm t)).2 ht
    simpa only [B, dif_pos h] using h.coeFn_toLp
  refine ⟨B, (memLp_two_iff_integrable_sq_norm mB.aestronglyMeasurable).2 ?_, hrep⟩
  apply hsq.integral_prod_left.congr
  filter_upwards [hrep] with t ht
  change (∫ ξ, ‖f (t,ξ)‖^2) = ‖B t‖^2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht] with ξ hξ
  rw [real_inner_self_eq_norm_sq, hξ]

private theorem forced_mode_increment {t : ℝ} (k a : ℝ) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 t) :
    forcedHeatMode k a g t = a + ∫ s in (0 : ℝ)..t, g s - k * forcedHeatMode k a g s := by
  let m := forcedHeatMode k a g
  obtain ⟨ac, hder⟩ := forcedHeatMode_evolution k a g hg
  have he := ac.integral_deriv_eq_sub
  have h : (∫ s in (0 : ℝ)..t, deriv m s) = ∫ s in (0 : ℝ)..t, g s - k * m s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hder] with s hs hst
    exact (hs (uIoc_subset_uIcc hst)).deriv
  change (∫ s in (0 : ℝ)..t, deriv m s) = m t - m 0 at he
  rw [h, show m 0 = a from (by simp [m,forcedHeatMode])] at he
  change m t = _
  linarith

/-- Original mild velocity, extended constantly outside its closed interval. -/
noncomputable def H1MildWindow.velocity {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (t : ℝ) : SpatialL2 :=
  (w.path.val.1 (projIcc 0 w.duration w.duration_pos.le t)).val 0

/-- Fourier transform of the complexification of a real spatial velocity. -/
noncomputable def realVelocityFourier : SpatialL2 →L[ℝ] ComplexL2 :=
  ((Lp.fourierTransformₗᵢ Space ComplexVector).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    complexifyL2LI.toContinuousLinearMap

set_option maxHeartbeats 1000000 in
/-- The actual spatial L² Fourier path is the primitive of its square-integrable
time derivative. Its derivative has the viscous multiplier and negative projected
physical convection in each frequency. -/
theorem h1_mild_window_fourier_evolution {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) :
    ∃ B : ℝ → ComplexL2, MemLp B 2 (volume.restrict (Ioc 0 w.duration)) ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 w.duration), ⇑(B s) =ᵐ[volume] fun ξ =>
        -(heatDampingRate ν ξ • (realVelocityFourier (w.velocity s)) ξ) -
          (realVelocityFourier (LerayMultiplier.realLeray (restartConvection w.path w.path s))) ξ) ∧
      ∀ t ∈ Icc (0 : ℝ) w.duration, realVelocityFourier (w.velocity t) =
        realVelocityFourier (d.val 0) + ∫ s in (0 : ℝ)..t, B s := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 w.duration)
  let A := realVelocityFourier (d.val 0)
  let k := heatDampingRate ν
  obtain ⟨U, hU, trace, hD⟩ := h1_mild_window_spectral_dissipation w
  obtain ⟨F, hF, hf, hrep⟩ := exists_restart_forcing_fourier w.path
  have hk : Measurable k := by
    change Measurable (fun ξ : Space => 4 * Real.pi^2 * ν * ‖ξ‖^2)
    fun_prop
  have hKU : MemLp (fun z : ℝ × Space => k z.2 • U z) 2 (μ.prod volume) := by
    apply (memLp_two_iff_integrable_sq_norm ((hk.comp measurable_snd).smul hU).aestronglyMeasurable).2
    refine (hD.const_mul ((4 * Real.pi^2 * ν)^2)).congr (Eventually.of_forall fun z => ?_)
    change _ = ‖k z.2 • U z‖ ^ 2
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    dsimp [k, heatDampingRate]
    ring
  let R := fun z : ℝ × Space => -(k z.2 • U z) - F z
  have hR : MemLp R 2 (μ.prod volume) := hKU.neg.sub hf
  have mR : Measurable R := (((hk.comp measurable_snd).smul hU).neg.sub hF)
  obtain ⟨B, hB, hBr⟩ := spectral_L2_family_of_product mR hR
  have htime : ∀ᵐ s ∂μ, s ∈ Ioc 0 w.duration := ae_restrict_mem measurableSet_Ioc
  have tr (t : ℝ) (ht : t ∈ Icc 0 w.duration) : (fun ξ => U (t,ξ)) =ᵐ[volume] realVelocityFourier (w.velocity t) := by
    change (fun ξ => U (t,ξ)) =ᵐ[volume] realVelocityFourier ((w.path.val.1 (projIcc 0 w.duration w.duration_pos.le t)).val 0)
    rw [projIcc_of_mem _ ht]
    exact trace ⟨t,ht⟩
  refine ⟨B, hB, ?_, ?_⟩
  · filter_upwards [htime,hBr,hrep] with s hs hb hfs
    filter_upwards [hb,tr s ⟨hs.1.le,hs.2⟩,hfs] with ξ hb' hu' hf'
    rw [hb']
    exact congrArg₂ (fun u f : ComplexVector => -(k ξ • u) - f) hu' hf'
  intro t ht
  by_cases zero : t = 0
  · subst t
    change realVelocityFourier ((w.path.val.1 (projIcc 0 w.duration w.duration_pos.le 0)).val 0) = _
    simp only [projIcc_of_mem _ ht, w.initial, intervalIntegral.integral_same, add_zero]
  let τ := (volume : Measure ℝ).restrict (Ioc 0 t)
  have htpos := lt_of_le_of_ne ht.1 (Ne.symm zero)
  have sub : Ioc (0 : ℝ) t ⊆ Ioc 0 w.duration := Ioc_subset_Ioc le_rfl ht.2
  have small : τ.prod (volume : Measure Space) ≤ μ.prod volume := Measure.prod_mono (Measure.restrict_mono sub le_rfl) le_rfl
  have hbτ := (hB.integrable (by norm_num)).mono_measure (Measure.restrict_mono sub le_rfl)
  have hri := coe_integral_L2_family hbτ (hR.mono_measure small)
    ((ae_restrict_of_ae_restrict_of_subset sub hBr).mono fun _ hs => hs.symm)
  let b := stdOrthonormalBasis ℝ ComplexVector
  let L := fun i => innerSL ℝ (b i)
  let mode := fun i (z : ℝ × Space) =>
    forcedHeatMode (k z.2) (L i (A z.2)) (fun s => -L i (F (s,z.2))) z.1
  have hm i : Measurable (mode i) := by
    let a := fun ξ : Space => L i (A ξ)
    let src := fun z : Space × ℝ => -L i (F (z.2,z.1))
    have ha : Measurable a := (L i).continuous.measurable.comp (Lp.stronglyMeasurable A).measurable
    have hsrc : Measurable src := ((L i).continuous.measurable.comp (hF.comp measurable_swap)).neg
    change Measurable ((fun z : Space × ℝ => forcedHeatMode (k z.1) (a z.1) (fun s => src (z.1,s)) z.2) ∘ (Prod.swap : ℝ × Space → Space × ℝ))
    exact (measurable_forcedHeatMode hk ha hsrc).comp measurable_swap
  have eqAt i (s : Icc (0 : ℝ) w.duration) (hs : 0 < s.val) :
      (fun ξ => L i (U (s.val,ξ))) =ᵐ[volume] fun ξ => mode i (s.val,ξ) :=
    ((trace s).fun_comp (L i)).trans (h1_mild_window_fourier_mode w hF hf hrep (L i) s hs)
  have hAll i : ∀ᵐ ξ ∂(volume : Measure Space), ∀ᵐ s ∂τ, L i (U (s,ξ)) = mode i (s,ξ) := by
    have hjoint : (fun z => L i (U z)) =ᵐ[τ.prod volume] mode i := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun ((L i).continuous.measurable.comp hU) (hm i))).2
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := t))] with s hs
      exact eqAt i ⟨s,hs.1.le,hs.2.trans ht.2⟩ hs.1
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hjoint)
  have fi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have ri := (memLp_two_iff_integrable_sq_norm hR.aestronglyMeasurable).1 hR
  rw [intervalIntegral.integral_of_le ht.1]
  apply Lp.ext
  filter_upwards [tr t ht,hri,ae_all_iff.2 (fun i => eqAt i ⟨t,ht⟩ htpos),ae_all_iff.2 hAll,
    (fi.mono_measure small).prod_left_ae,(ri.mono_measure small).prod_left_ae,Lp.coeFn_add A (∫ s, B s ∂τ)]
    with ξ hut hb hend hpath hfi hrr hadd
  change realVelocityFourier (w.velocity t) ξ = (A + ∫ s, B s ∂τ) ξ
  rw [hadd, Pi.add_apply, hb, ← hut]
  have FR : IntervalIntegrable (fun s => F (s,ξ)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
      (((memLp_two_iff_integrable_sq_norm (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2 hfi).integrable (by norm_num))
  have RR : Integrable (fun s => R (s,ξ)) τ :=
    ((memLp_two_iff_integrable_sq_norm (mR.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2 hrr).integrable (by norm_num)
  apply b.repr.injective
  ext i
  simp only [b.repr_apply_apply]
  change L i (U (t,ξ)) = L i (A ξ + ∫ s, R (s,ξ) ∂τ)
  rw [map_add, ← (L i).integral_comp_comm RR, hend i]
  have FL : IntervalIntegrable (fun s => -L i (F (s,ξ))) volume 0 t :=
    (show IntervalIntegrable (fun s => L i (F (s,ξ))) volume 0 t from
      ⟨(L i).integrable_comp FR.1, (L i).integrable_comp FR.2⟩).neg
  rw [show mode i (t,ξ) = _ from forced_mode_increment (k ξ) (L i (A ξ)) _ FL,
    intervalIntegral.integral_of_le ht.1]
  congr 1
  apply integral_congr_ae
  filter_upwards [hpath i] with s hs
  change -L i (F (s,ξ)) - k ξ * mode i (s,ξ) = L i (-(k ξ • U (s,ξ)) - F (s,ξ))
  rw [map_sub,map_neg,map_smul,← hs]
  simp only [smul_eq_mul]
  ring

private theorem primitive_ac_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) {g v : ℝ → E} (a : E) (hg : IntervalIntegrable g volume 0 T)
    (h : ∀ t ∈ Icc (0 : ℝ) T, v t = a + ∫ s in (0 : ℝ)..t, g s) :
    AbsolutelyContinuousOnInterval v 0 T ∧
      ∀ᵐ s ∂volume.restrict (Ioc 0 T), HasDerivAt v (g s) s := by
  let V := fun t => a + ∫ s in (0 : ℝ)..t, g s
  let N := fun t => ∫ s in (0 : ℝ)..t, ‖g s‖
  have hc : AbsolutelyContinuousOnInterval N 0 T :=
    hg.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hix (x : ℝ) (hx : x ∈ Icc 0 T) : IntervalIntegrable g volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).2 (hg.1.mono_set (Ioc_subset_Ioc le_rfl hx.2))
  have bound (x y : ℝ) (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) : dist (v x) (v y) ≤ dist (N x) (N y) := by
    rw [h x hx, h y hy, dist_add_left, dist_eq_norm, Real.dist_eq]
    dsimp only [N]
    rw [intervalIntegral.integral_interval_sub_left (hix x hx) (hix y hy),
      intervalIntegral.integral_interval_sub_left (hix x hx).norm (hix y hy).norm]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  constructor
  · rw [absolutelyContinuousOnInterval_iff] at hc ⊢
    intro ε hε
    obtain ⟨δ, hδ, d⟩ := hc ε hε
    refine ⟨δ,hδ,fun E hi hj => ?_⟩
    refine (Finset.sum_le_sum fun i hmem => ?_).trans_lt (d E hi hj)
    exact bound _ _ (uIcc_of_le hT ▸ (hi.1 i hmem).1) (uIcc_of_le hT ▸ (hi.1 i hmem).2)
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T)),
      ae_restrict_of_ae hg.ae_hasDerivAt_integral, ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ T by rw [ae_iff]; simp)] with s hs hds hne
    have hst : s ∈ uIcc 0 T := uIcc_of_le hT ▸ ⟨hs.1.le,hs.2⟩
    have hder : HasDerivAt V (g s) s := (hds hst 0 left_mem_uIcc).const_add a
    apply hder.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 (lt_of_le_of_ne hs.2 hne)] with x hx
    exact h x ⟨hx.1.le,hx.2.le⟩

set_option maxHeartbeats 600000 in
/-- The actual real spatial L² velocity is absolutely continuous, has a
square-integrable strong derivative, and solves the projected NSE for almost
every time in the exact spatial Fourier representation. -/
theorem h1_mild_window_strong_evolution {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) :
    AbsolutelyContinuousOnInterval w.velocity 0 w.duration ∧
      ∃ q : ℝ → SpatialL2, MemLp q 2 (volume.restrict (Ioc 0 w.duration)) ∧
        (∀ t ∈ Icc (0 : ℝ) w.duration, w.velocity t = d.val 0 + ∫ s in (0 : ℝ)..t, q s) ∧
        ∀ᵐ s ∂volume.restrict (Ioc 0 w.duration), HasDerivAt w.velocity (q s) s ∧
          ⇑(realVelocityFourier (q s)) =ᵐ[volume] fun ξ =>
            -(heatDampingRate ν ξ • (realVelocityFourier (w.velocity s)) ξ) -
              (realVelocityFourier (LerayMultiplier.realLeray (restartConvection w.path w.path s))) ξ := by
  obtain ⟨B,hB,hres,iden⟩ := h1_mild_window_fourier_evolution w
  let R : ComplexL2 →L[ℝ] SpatialL2 := RealFourier.realPartL2CLM.comp
    ((Lp.fourierTransformₗᵢ Space ComplexVector).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
  have inverse (a : SpatialL2) : R (realVelocityFourier a) = a := by
    change RealFourier.realPartL2CLM (𝓕⁻ (𝓕 (complexifyL2 a))) = a
    rw [fourierInv_fourier_eq, RealFourier.realPartL2_complexify]
  let q := fun s => R (B s)
  have hq : MemLp q 2 (volume.restrict (Ioc 0 w.duration)) := R.comp_memLp' hB
  have hBi : IntervalIntegrable B volume 0 w.duration :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le w.duration_pos.le).2 (hB.integrable (by norm_num))
  have hqi : IntervalIntegrable q volume 0 w.duration := ⟨R.integrable_comp hBi.1, R.integrable_comp hBi.2⟩
  have eqn (t : ℝ) (ht : t ∈ Icc 0 w.duration) : w.velocity t = d.val 0 + ∫ s in (0 : ℝ)..t, q s := by
    have hBt : IntervalIntegrable B volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
        (hBi.1.mono_set (Ioc_subset_Ioc le_rfl ht.2))
    have h := congrArg R (iden t ht)
    simpa only [inverse, map_add, ← R.intervalIntegral_comp_comm hBt] using h
  obtain ⟨ac,hder⟩ := primitive_ac_deriv w.duration_pos.le (d.val 0) hqi eqn
  have hsder := (primitive_ac_deriv w.duration_pos.le (realVelocityFourier (d.val 0)) hBi iden).2
  refine ⟨ac, q, hq, eqn, ?_⟩
  filter_upwards [hder, hsder, hres] with s hd hsd hr
  have hder' : HasDerivAt (fun s => realVelocityFourier (w.velocity s)) (realVelocityFourier (q s)) s :=
    realVelocityFourier.hasFDerivAt.comp_hasDerivAt s hd
  exact ⟨hd, hder'.unique hsd ▸ hr⟩

end AttackOnStokes.QFAEquivalence3
