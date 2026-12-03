import QFASafeH1Restart.NonlinearRestart
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Spine.M02.Picard

set_option autoImplicit false

namespace MethbokeAddon.QuasiFeffermanA

open Filter MeasureTheory QFA.Representation QFA.Endpoints.Restart
open scoped ENNReal NNReal Topology

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A fixed unit interval separates the two singular endpoints when the
restart horizon varies. The majorant may depend on the neighborhood. -/
private theorem continuousWithinAt_duhamel_of_rescaling
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} {s : Set ℝ} {a : ℝ} (ha : a ∈ s)
    (hs : s ⊆ Set.Ioi 0) {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 1)
    (hm : ∀ t ∈ s, ContinuousOn (fun z : ℝ => F t (z*t)) (Set.Ioo 0 1))
    (hc : ∀ z ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt (fun t => F t (z*t)) s a)
    (hbound : ∀ᶠ t in 𝓝[s] a, ∀ z ∈ Set.Ioo (0 : ℝ) 1, ‖F t (z*t)‖ ≤ b z) :
    ContinuousWithinAt (fun t => ∫ r in (0 : ℝ)..t, F t r) s a := by
  have hI : ContinuousWithinAt (fun t => ∫ z in (0 : ℝ)..1, F t (z*t)) s a := by
    apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := b)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (hm t ht).aestronglyMeasurable_of_isSeparable measurableSet_Ioo (.of_separableSpace _)
    · filter_upwards [hbound] with t ht
      filter_upwards [volume.ae_ne (1 : ℝ)] with z hz h
      rw [Set.uIoc_of_le zero_le_one] at h
      exact ht z ⟨h.1, lt_of_le_of_ne h.2 hz⟩
    · exact hb
    · filter_upwards [volume.ae_ne (1 : ℝ)] with z hz h
      rw [Set.uIoc_of_le zero_le_one] at h
      exact hc z ⟨h.1, lt_of_le_of_ne h.2 hz⟩
  have he (t : ℝ) (ht : t ∈ s) :
      t • (∫ z in (0 : ℝ)..1, F t (z*t)) = ∫ r in (0 : ℝ)..t, F t r := by
    rw [intervalIntegral.integral_comp_mul_right (F t) (ne_of_gt (hs ht)),
      zero_mul, one_mul, smul_inv_smul₀ (ne_of_gt (hs ht))]
  exact (continuousWithinAt_id.smul hI).congr (fun t ht => (he t ht).symm) (he a ha).symm

private theorem continuousOn_timeKernel_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → SpatialL2 →L[ℝ] E} {b : ℝ → ℝ}
    (hK : ∀ v, ContinuousOn (fun r => K r v) (Set.Ioi 0))
    (hb : ContinuousOn b (Set.Ioi 0)) (hbound : ∀ r > 0, ‖K r‖ ≤ b r)
    {s : Set ℝ} {d : ℝ → ℝ} {f : ℝ → SpatialL2}
    (hd : ContinuousOn d s) (hpos : Set.MapsTo d s (Set.Ioi 0)) (hf : ContinuousOn f s) :
    ContinuousOn (fun t => K (d t) (f t)) s := by
  intro t ht
  have hz := tendsto_iff_norm_sub_tendsto_zero.mp (hf t ht)
  have hsmall : Tendsto (fun r => K (d r) (f r - f t)) (𝓝[s] t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun r => b (d r) * ‖f r - f t‖)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((K (d r)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (hbound (d r) (hpos hr)) (norm_nonneg _))
    · simpa only [Function.comp_apply, mul_zero] using ((hb.comp hd hpos) t ht).tendsto.mul hz
  have hfixed := ((hK (f t)).comp hd hpos) t ht
  change Tendsto (fun r => K (d r) (f r)) (𝓝[s] t) (𝓝 (K (d t) (f t)))
  simpa only [map_sub, sub_add_cancel, zero_add, Function.comp_apply] using hsmall.add hfixed.tendsto

/-- Continuity at every positive horizon for a heat kernel with an integrable
power singularity, including the upper endpoint of the forcing window. -/
private theorem continuousOn_power_duhamel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T p C D M : ℝ}
    (hp : -1 < p) (hp' : p ≤ 0) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    {K : ℝ → SpatialL2 →L[ℝ] E}
    (hc : ∀ v, ContinuousOn (fun r => K r v) (Set.Ioi 0))
    (hK : ∀ r > 0, ‖K r‖ ≤ C + D * r ^ p)
    {f : ℝ → SpatialL2} (hf : ContinuousOn f (Set.Ioc 0 T))
    (hn : ∀ r ∈ Set.Ioc 0 T, ‖f r‖ ≤ M * r ^ (-(1/4) : ℝ)) :
    ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, K r (f (t-r))) (Set.Ioc 0 T) := by
  let q : ℝ := -(1/4)
  have hq : q ≤ 0 := by norm_num [q]
  have hb : ContinuousOn (fun r : ℝ => C + D * r ^ p) (Set.Ioi 0) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_id.rpow_const
      (fun r hr => Or.inl (ne_of_gt hr))))
  have htime {t z : ℝ} (ht : t ∈ Set.Ioc 0 T) (hz : z ∈ Set.Ioo 0 1) :
      t - z*t ∈ Set.Ioc 0 T :=
    ⟨sub_pos.mpr (mul_lt_of_lt_one_left ht.1 hz.2),
      (sub_le_self _ (mul_nonneg hz.1.le ht.1.le)).trans ht.2⟩
  intro a ha
  let m := a/2
  have hm : 0 < m := half_pos ha.1
  let w := fun (e z : ℝ) => z ^ e * (1-z) ^ q
  let b := fun z => (C * M * m ^ q) * w 0 z + (D * m ^ p * M * m ^ q) * w p z
  have hi (e : ℝ) (he : -1 < e) : IntervalIntegrable (w e) volume 0 1 :=
    (duhamel_power_integral (T := 1) zero_lt_one he (by norm_num [q])).1
  apply continuousWithinAt_duhamel_of_rescaling (F := fun t r => K r (f (t-r))) (b := b) ha (fun _ h => h.1)
    (((hi 0 (by norm_num)).const_mul (C*M*m^q)).add ((hi p hp).const_mul (D*m^p*M*m^q)))
  · intro t ht
    apply continuousOn_timeKernel_apply hc hb hK (continuous_id.mul continuous_const).continuousOn
      (fun z hz => mul_pos hz.1 ht.1)
    exact hf.comp (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
      (fun z hz => htime ht hz)
  · intro z hz
    apply continuousOn_timeKernel_apply hc hb hK (continuous_const.mul continuous_id).continuousOn
      (fun t ht => mul_pos hz.1 ht.1) _ a ha
    exact hf.comp (continuous_id.sub (continuous_const.mul continuous_id)).continuousOn
      (fun t ht => htime ht hz)
  · have hm' : ∀ᶠ t in 𝓝[Set.Ioc 0 T] a, m < t :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self ha.1))
    filter_upwards [self_mem_nhdsWithin, hm'] with t ht ht'
    intro z hz
    have h₁ := hK (z*t) (mul_pos hz.1 ht.1)
    have h₂ := hn (t-z*t) (htime ht hz)
    change ‖f (t-z*t)‖ ≤ M * (t-z*t)^q at h₂
    conv_rhs at h₂ => rw [show t-z*t = (1-z)*t by ring, Real.mul_rpow (sub_nonneg.mpr hz.2.le) ht.1.le]
    rw [Real.mul_rpow hz.1.le ht.1.le] at h₁
    have hk : ‖K (z*t)‖ ≤ C + D * (z^p * m^p) := h₁.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hm ht'.le hp') (Real.rpow_nonneg hz.1.le _)) hD))
    have hforce : ‖f (t-z*t)‖ ≤ M * ((1-z)^q * m^q) := h₂.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hm ht'.le hq) (Real.rpow_nonneg (sub_nonneg.mpr hz.2.le) _)) hM)
    apply (((K (z*t)).le_opNorm _).trans (mul_le_mul hk hforce (norm_nonneg _)
      (add_nonneg hC (mul_nonneg hD (mul_nonneg (Real.rpow_nonneg hz.1.le _)
        (Real.rpow_nonneg hm.le _)))))).trans_eq
    dsimp only [b, w]
    rw [Real.rpow_zero]
    ring

/-- The H¹-valued nonlinear correction is continuous up to both ends of the window. -/
theorem continuousOn_restartDuhamel {ν T : ℝ} (hν : 0 < ν) (x : PhysicalRestartPath T) :
    ContinuousOn (restartDuhamel (T := T) hν x) (Set.Icc 0 T) := by
  let D := 3 * (Real.sqrt ν)⁻¹
  have hK (r : ℝ) (hr : 0 < r) : ‖projectedWholeSpaceHeatKernel hν r‖ ≤ 1 + D * r ^ (-(1/2) : ℝ) := by
    apply (norm_projectedWholeSpaceHeatKernel_le hν hr).trans_eq
    rw [Real.sqrt_mul hν.le, mul_inv, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
    dsimp [D]
    ring
  have hpos : ContinuousOn (restartDuhamel (T := T) hν x) (Set.Ioc 0 T) :=
    continuousOn_power_duhamel (by norm_num) (by norm_num) zero_le_one
      (show 0 ≤ D by dsimp [D]; positivity) (by positivity)
      (continuousOn_projectedWholeSpaceHeatKernel hν) hK (continuousOn_restartConvection x x)
      (fun r hr => norm_restartConvection_le x x hr)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | hp
  · subst t
    exact continuousWithinAt_restartDuhamel_zero hν x
  · apply (hpos t ⟨hp, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with r hr h
    exact ⟨h, hr.2⟩

/-- Each L³-valued integral representing the physical weak derivative of
the Duhamel term varies continuously at positive elapsed times. -/
theorem continuousOn_restartDuhamelGradient {ν T : ℝ} (hν : 0 < ν) (j : Fin 3)
    (x : PhysicalRestartPath T) :
    ContinuousOn (fun t => ∫ r in (0 : ℝ)..t,
      projectedHeatGradientKernel hν j r (restartConvection x x (t-r))) (Set.Ioc 0 T) := by
  let D := Real.sqrt (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) *
    (ν/2)^(-(3/4) : ℝ)
  have hc (v : SpatialL2) : ContinuousOn (fun r => projectedHeatGradientKernel hν j r v) (Set.Ioi 0) := by
    intro t ht
    have hh := continuousOn_projectedHeatGradientKernel_apply (T := t+1) hν j
      (f := fun _ => v) continuousOn_const
    exact (hh.continuousAt (Ioo_mem_nhds ht (lt_add_one t))).continuousWithinAt
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (half_pos hν).le _)
  have hK (r : ℝ) (hr : 0 < r) : ‖projectedHeatGradientKernel hν j r‖ ≤ 0 + D*r^(-(3/4) : ℝ) := by
    rw [zero_add]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD (Real.rpow_nonneg hr.le _))
    intro v
    rw [projectedHeatGradientKernel, dif_pos hr, Lp.norm_def,
      eLpNorm_congr_ae (projectedHeatGradientL3_ae hν hr j v)]
    exact (projectedWholeSpaceHeatKernel_gradient_L3 hν hr v j).2
  exact continuousOn_power_duhamel (by norm_num) (by norm_num) le_rfl hD (by positivity)
    hc hK (continuousOn_restartConvection x x) (fun r hr => norm_restartConvection_le x x hr)

/-- Package the Bochner integral and its three derivatives in the complete
path space on which the uniform half-Lipschitz estimate is used. -/
noncomputable def restartDuhamelPath {ν T : ℝ} (hν : 0 < ν) (x : PhysicalRestartPath T) :
    PhysicalRestartPath T := by
  let V := BoundedContinuousFunction.mkOfCompact (⟨_, (continuousOn_restartDuhamel hν x).restrict⟩ :
    C(Set.Icc (0 : ℝ) T, PhysicalH1Sigma))
  let G (j : Fin 3) (t : ℝ) := ∫ r in (0 : ℝ)..t,
    projectedHeatGradientKernel hν j r (restartConvection x x (t-r))
  let W (j : Fin 3) (t : Set.Ioc (0 : ℝ) T) := t.val ^ (1 / 4 : ℝ) • G j t.val
  have hc (j : Fin 3) : Continuous (W j) :=
    (continuous_subtype_val.rpow_const (fun t => Or.inl t.property.1.ne')).smul
      ((continuousOn_restartDuhamelGradient hν j x).restrict)
  let A := Real.sqrt (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) *
    (ν/2)^(-(3/4) : ℝ)
  let M := 3 * ‖physicalH1SigmaL6‖ * ‖x‖ * ‖x‖
  let B := ∫ z in (0 : ℝ)..1, z ^ (-(3/4) : ℝ) * (1-z)^(-(1/4) : ℝ)
  have hs (t : Set.Ioc (0 : ℝ) T) : Set.Ioo 0 t.val ⊆ Set.Ioc 0 T :=
    fun r hr => ⟨hr.1, hr.2.le.trans t.property.2⟩
  have hn (j : Fin 3) (t : Set.Ioc (0 : ℝ) T) : ‖W j t‖ ≤ T ^ (1 / 4 : ℝ) * (A*M*B) := by
    have hg : ‖G j t.val‖ ≤ A*M*B := (projectedHeatGradient_weighted_duhamel hν t.property.1 j
      ((continuousOn_restartConvection x x).mono (hs t))
      (fun r hr => norm_restartConvection_le x x (hs t hr))).2
    exact (norm_smul_le _ _).trans (mul_le_mul
      (by rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg t.property.1.le _)]
          exact Real.rpow_le_rpow t.property.1.le t.property.2 (by norm_num))
      hg (norm_nonneg _) (Real.rpow_nonneg (t.property.1.le.trans t.property.2) _))
  let Q (j : Fin 3) := BoundedContinuousFunction.ofNormedAddCommGroup (W j) (hc j) _ (hn j)
  refine ⟨(V, Q), ?_⟩
  change (V, Q) ∈ restartPathGraph T
  simp only [restartPathGraph, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_comap]
  intro t j
  change ⇑(t.val ^ (1/4 : ℝ) • (restartDuhamel hν x t.val).val j.succ) =ᵐ[volume] ⇑(W j t)
  have he := projectedHeatGradient_weighted_duhamel_ae hν t.property.1 j
    ((continuousOn_restartConvection x x).mono (hs t))
    (fun r hr => norm_restartConvection_le x x (hs t hr))
  exact (Lp.coeFn_smul _ _).trans ((he.const_smul _).trans (Lp.coeFn_smul _ _).symm)

theorem restartDuhamelPath_apply {ν T : ℝ} (hν : 0 < ν) (x : PhysicalRestartPath T)
    (t : Set.Icc (0 : ℝ) T) :
    (restartDuhamelPath hν x).val.1 t = restartDuhamel hν x t.val := rfl

private theorem restartPath_norm_le_of_physical_bounds {T b : ℝ} (hb : 0 ≤ b)
    (x : PhysicalRestartPath T) (hV : ∀ t, ‖x.val.1 t‖ ≤ b)
    (hG : ∀ (t : Set.Ioc (0 : ℝ) T) (j : Fin 3),
      let t₀ : Set.Icc (0 : ℝ) T := ⟨t.val, t.property.1.le, t.property.2⟩
      t.val ^ (1/4 : ℝ) * (eLpNorm ((x.val.1 t₀).val j.succ) 3 volume).toReal ≤ b) :
    ‖x‖ ≤ b := by
  change max ‖x.val.1‖ ‖x.val.2‖ ≤ b
  refine max_le ((BoundedContinuousFunction.norm_le hb).mpr hV)
    ((pi_norm_le_iff_of_nonneg hb).mpr fun j => (BoundedContinuousFunction.norm_le hb).mpr ?_)
  intro t
  let t₀ : Set.Icc (0 : ℝ) T := ⟨t.val, t.property.1.le, t.property.2⟩
  let g := (x.val.1 t₀).val j.succ
  have he : ⇑(x.val.2 j t) =ᵐ[volume] (t.val^(1/4 : ℝ) • ⇑g) :=
    (restartPath_compatible x t j).symm.trans (Lp.coeFn_smul _ _)
  rw [Lp.norm_def, eLpNorm_congr_ae he, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg t.property.1.le _)]
  exact hG t j

private theorem restartPath_sub_apply {T : ℝ} (x y : PhysicalRestartPath T)
    (t : Set.Icc (0 : ℝ) T) : (x-y).val.1 t = x.val.1 t - y.val.1 t := rfl

private theorem restartDuhamelPath_sub_apply {ν T : ℝ} (hν : 0 < ν)
    (x y : PhysicalRestartPath T) (t : Set.Icc (0 : ℝ) T) :
    ((restartDuhamelPath (T := T) hν x - restartDuhamelPath (T := T) hν y).val.1 t) =
      restartDuhamel (T := T) hν x t.val - restartDuhamel (T := T) hν y t.val := rfl

private theorem restartDuhamel_at_zero {ν T : ℝ} (hν : 0 < ν) (x : PhysicalRestartPath T) :
    restartDuhamel hν x 0 = 0 := intervalIntegral.integral_same

attribute [local irreducible] restartPathGraph physicalH1SigmaL6 restartDuhamelPath restartDuhamel

theorem restartDuhamelPath_zero {ν T : ℝ} (hν : 0 < ν) :
    restartDuhamelPath hν (0 : PhysicalRestartPath T) = 0 := by
  apply (norm_le_zero_iff (a := restartDuhamelPath hν (0 : PhysicalRestartPath T))).mp
  apply restartPath_norm_le_of_physical_bounds (T := T) (b := 0) le_rfl
  · intro t
    rw [restartDuhamelPath_apply, restartDuhamel_zero_path, norm_zero]
  · intro t j
    dsimp only
    rw [restartDuhamelPath_apply, restartDuhamel_zero_path]
    change t.val ^ (1/4 : ℝ) * (eLpNorm (⇑(0 : SpatialL2)) 3 volume).toReal ≤ 0
    rw [eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero, ENNReal.toReal_zero, mul_zero]

private theorem bound_on_Icc_from_Ioc {T b : ℝ} (f : ℝ → ℝ) (hz : f 0 ≤ b)
    (hp : ∀ t ∈ Set.Ioc 0 T, f t ≤ b) (t : Set.Icc (0 : ℝ) T) : f t ≤ b := by
  rcases eq_or_lt_of_le t.property.1 with h | h
  · rw [← h]
    exact hz
  · exact hp t ⟨h, t.property.2⟩

set_option maxHeartbeats 3200000 in
/-- The pointwise estimates control the distance in the complete path space. -/
theorem norm_restartDuhamelPath_sub_le {ν T R : ℝ} (hν : 0 < ν)
    (h : RestartDuhamelHalfBound hν R T) (x y : PhysicalRestartPath T)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖restartDuhamelPath hν x - restartDuhamelPath hν y‖ ≤ (1/2 : ℝ)*‖x-y‖ := by
  apply restartPath_norm_le_of_physical_bounds (T := T) (b := (1/2 : ℝ) * ‖x-y‖)
    (mul_nonneg (by norm_num) (norm_nonneg (x-y))) (restartDuhamelPath hν x - restartDuhamelPath hν y)
  · intro t
    let f := fun s => ‖restartDuhamel (T := T) hν x s - restartDuhamel (T := T) hν y s‖
    have hz : f 0 ≤ (1/2 : ℝ)*‖x-y‖ := by
      simp only [f, restartDuhamel_at_zero, sub_zero, norm_zero]
      exact mul_nonneg (by norm_num) (norm_nonneg (x-y))
    exact (congrArg norm (restartDuhamelPath_sub_apply (T := T) hν x y t)).le.trans
      (bound_on_Icc_from_Ioc f hz (fun s hs => (h x y hx hy s hs).1) t)
  · intro t j
    dsimp only
    let t₀ : Set.Icc (0 : ℝ) T := ⟨t.val, t.property.1.le, t.property.2⟩
    rw [restartDuhamelPath_sub_apply (T := T) hν x y t₀]
    exact (h x y hx hy t.val t.property).2 j

/-- A half-contractive correction to a free path has a unique fixed point in the doubled ball. -/
theorem exists_unique_sub_half_contraction {P : Type*} [NormedAddCommGroup P]
    [CompleteSpace P] (L : ℝ) (hL : 0 ≤ L) (v : P) (hv : ‖v‖ ≤ L)
    (D : P → P) (hzero : D 0 = 0)
    (hh : ∀ x y, ‖x‖ ≤ 2*L → ‖y‖ ≤ 2*L → ‖D x - D y‖ ≤ (1/2 : ℝ)*‖x-y‖) :
    ∃! x : P, ‖x‖ ≤ 2*L ∧ x = v - D x := by
  let B : Set P := Metric.closedBall 0 (2*L)
  have hmem (x : P) : x ∈ B ↔ ‖x‖ ≤ 2*L := by
    change dist x 0 ≤ _ ↔ _
    rw [dist_zero_right]
  have hz : ‖(0 : P)‖ ≤ 2*L := by simpa only [norm_zero] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL)
  have hself (x : B) : v - D x.val ∈ B := by
    have hx := (hmem x.val).mp x.property
    have hd := hh x.val 0 hx hz
    simp only [hzero, sub_zero] at hd
    exact (hmem _).mpr ((norm_sub_le _ _).trans (by linarith))
  let F : B → B := fun x => ⟨v - D x.val, hself x⟩
  let k : ℝ≥0 := 1/2
  have lip : LipschitzWith k F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (v - D x.val) (v - D y.val) ≤ (k : ℝ) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm, show (v-D x.val)-(v-D y.val) = -(D x.val-D y.val) by abel,
      norm_neg]
    simpa [k] using hh x.val y.val ((hmem _).mp x.property) ((hmem _).mp y.property)
  letI : CompleteSpace B := (Metric.isClosed_closedBall (x := (0 : P)) (ε := 2*L)).isComplete.completeSpace_coe
  obtain ⟨x, hfix, unique⟩ := AttackOnStokes.Picard.existsUnique_fixedPoint F
    (⟨0, (hmem _).mpr hz⟩ : B) (by norm_num [k]) lip
  refine ⟨x.val, ⟨(hmem _).mp x.property, (congrArg Subtype.val hfix).symm⟩, ?_⟩
  intro y hy
  let z : B := ⟨y, (hmem y).mpr hy.1⟩
  have he : F z = z := Subtype.ext hy.2.symm
  exact congrArg Subtype.val (unique z he)

set_option maxHeartbeats 3200000 in
/-- For every whole-space solenoidal H¹ datum, the physical mild restart
equation has a solution on a positive time window, unique in the chosen ball. -/
theorem exists_unique_mild_restart_in_ball {ν : ℝ} (hν : 0 < ν) (v : PhysicalH1Sigma) :
    ∃ T R : ℝ, 0 < T ∧ 0 ≤ R ∧ ∃! x : PhysicalRestartPath T,
      ‖x‖ ≤ R ∧ x = freeHeatRestartPath hν T v - restartDuhamelPath hν x := by
  let L := max 1 (Real.sqrt (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) *
    ν^(-(1/4) : ℝ)) * ‖v‖
  have hL : 0 ≤ L := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (norm_nonneg _)
  let R := 2*L
  have hR : 0 ≤ R := mul_nonneg (by norm_num) hL
  obtain ⟨T, hT, hs⟩ := exists_restartDuhamel_half_bound hν R
  refine ⟨T, R, hT, hR, ?_⟩
  exact @exists_unique_sub_half_contraction ↥(PhysicalRestartPath T) _ (physicalRestartPathComplete T)
    L hL (freeHeatRestartPath hν T v) (norm_freeHeatRestartPath_le hν T v)
    (restartDuhamelPath (T := T) hν) (restartDuhamelPath_zero (T := T) hν)
    (norm_restartDuhamelPath_sub_le (T := T) (R := R) hν hs)

set_option maxHeartbeats 800000 in
/-- The selected pre-cutoff Leray–Hopf trace is the initial graph datum
of a local physical mild future. Time in the integral is elapsed since the
selected restart. Agreement with the weak path at later times requires comparison. -/
theorem SafeH1Restart.exists_local_mild_future
    {S ν : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (r : SafeH1Restart S ν a u G) (hν : 0 < ν) :
    ∃ (T : Set.Ioi (0 : ℝ)) (x : PhysicalRestartPath T.val),
      x.val.1 ⟨0, le_rfl, T.property.le⟩ = r.datum ∧
      ∀ t : Set.Icc (0 : ℝ) T.val, x.val.1 t =
        wholeSpaceHeatH1Sigma hν.le t.property.1 r.datum -
          ∫ s in (0 : ℝ)..t.val, projectedWholeSpaceHeatKernel hν s
            (restartConvection x x (t.val - s)) := by
  obtain ⟨T, R, hT, _, x, hx, _⟩ := exists_unique_mild_restart_in_ball hν r.datum
  have he (t : Set.Icc (0 : ℝ) T) :
      x.val.1 t = (freeHeatRestartPath hν T r.datum).val.1 t - restartDuhamel hν x t.val := by
    simpa only [restartPath_sub_apply, restartDuhamelPath_apply] using
      congrArg (fun y : PhysicalRestartPath T => y.val.1 t) hx.2
  refine ⟨⟨T, hT⟩, x, ?_, ?_⟩
  · have h := he ⟨0, le_rfl, hT.le⟩
    rw [freeHeatRestartPath_initial hν hT.le] at h
    simpa only [restartDuhamel_at_zero, sub_zero] using h
  · intro t
    have hu : (freeHeatRestartPath hν T r.datum).val.1 t =
        wholeSpaceHeatH1Sigma hν.le t.property.1 r.datum := by
      change wholeSpaceHeatH1Sigma hν.le (le_max_right t.val 0) r.datum = _
      simp only [max_eq_left t.property.1]
    simpa only [hu, restartDuhamel] using he t

end MethbokeAddon.QuasiFeffermanA
