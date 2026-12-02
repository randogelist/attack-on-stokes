import QFASafeH1Restart.ConditionalTail

set_option autoImplicit false

namespace MethbokeAddon.QuasiFeffermanA

open Filter FourierTransform MeasureTheory QFA.Representation QFA.Endpoints.Restart
open scoped BigOperators ENNReal FourierTransform NNReal Topology

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

attribute [local irreducible] restartPathGraph physicalH1SigmaL6 convectionCoordinate

/-- Strong continuity of the free evolution on the physical H¹ graph,
including the datum at elapsed time zero. -/
theorem continuous_wholeSpaceHeatH1Sigma {ν : ℝ} (hν : 0 ≤ ν) (v : PhysicalH1Sigma) :
    Continuous (fun t : ℝ => wholeSpaceHeatH1Sigma hν (le_max_right t 0) v) := by
  have hc (z : SpatialL2) : Continuous (fun t : ℝ => realWholeSpaceHeat hν (le_max_right t 0) z) := by
    let T := Lp.fourierTransformₗᵢ Space QFA.Endpoints.Agmon.ComplexVector
    exact RealFourier.realPartL2CLM.continuous.comp (T.symm.continuous.comp
      (continuous_wholeSpaceHeatFourier hν (𝓕 (QFA.Endpoints.Representation.complexifyL2 z))))
  apply Continuous.subtype_mk
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => SpatialL2)
  apply e.symm.continuous.comp
  apply continuous_pi
  intro i
  exact Fin.cases (hc (v.val 0)) (fun j => hc (v.val j.succ)) i

private theorem projectedHeat_eq_freeHeat {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (v : PhysicalH1Sigma) :
    projectedWholeSpaceHeatKernel hν t (v.val 0) = wholeSpaceHeatH1Sigma hν.le ht.le v := by
  apply physicalH1Sigma_velocity_injective
  change (projectedWholeSpaceHeatKernel hν t (v.val 0)).val 0 = realWholeSpaceHeat hν.le ht.le (v.val 0)
  rw [projectedWholeSpaceHeatKernel_velocity hν ht,
    (LeraySolenoidal.realLeray_eq_self_iff_solenoidal _).mpr (physicalH1Sigma_solenoidal v)]

/-- The free derivative from H¹ data only costs a quarter power of elapsed time. -/
theorem norm_weightedFreeHeatGradient_le {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (j : Fin 3) (v : PhysicalH1Sigma) :
    ‖t ^ (1 / 4 : ℝ) • projectedHeatGradientKernel hν j t (v.val 0)‖ ≤
      Real.sqrt (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) *
        ν ^ (-(1 / 4) : ℝ) * ‖v.val j.succ‖ := by
  let g := projectedHeatGradientL3 hν ht j (v.val 0)
  have he := projectedHeatGradientL3_ae hν ht j (v.val 0)
  rw [projectedHeat_eq_freeHeat hν ht v] at he
  have hn : ‖g‖ = (eLpNorm (realWholeSpaceHeat hν.le ht.le (v.val j.succ)) 3 volume).toReal := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae he)
  rw [projectedHeatGradientKernel, dif_pos ht, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  change t ^ (1 / 4 : ℝ) * ‖g‖ ≤ _
  rw [hn]
  apply (mul_le_mul_of_nonneg_left (realWholeSpaceHeat_L3_bound hν ht (v.val j.succ)).2
    (Real.rpow_nonneg ht.le _)).trans_eq
  rw [Real.mul_rpow hν.le ht.le, Real.rpow_neg ht.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos ht (1 / 4 : ℝ))]

/-- The free evolution belongs to the complete restart space, with the
weighted L³ gradient representing the weak derivative of its H¹ component. -/
noncomputable def freeHeatRestartPath {ν : ℝ} (hν : 0 < ν) (T : ℝ)
    (v : PhysicalH1Sigma) : PhysicalRestartPath T := by
  let U (t : Set.Icc (0 : ℝ) T) := wholeSpaceHeatH1Sigma hν.le (le_max_right t.val 0) v
  have hU : Continuous U := (continuous_wholeSpaceHeatH1Sigma hν.le v).comp continuous_subtype_val
  let V := BoundedContinuousFunction.ofNormedAddCommGroup U hU ‖v‖
    (fun t => norm_wholeSpaceHeatH1Sigma_le hν.le _ v)
  let G (j : Fin 3) (t : Set.Ioc (0 : ℝ) T) :=
    t.val ^ (1 / 4 : ℝ) • projectedHeatGradientKernel hν j t.val (v.val 0)
  have hG (j : Fin 3) : Continuous (G j) := by
    have hc := continuousOn_projectedHeatGradientKernel_apply (T := T + 1) hν j
      (f := fun _ => v.val 0) continuousOn_const
    have hi : Set.Ioc (0 : ℝ) T ⊆ Set.Ioo 0 (T + 1) :=
      fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 (lt_add_one T)⟩
    exact (continuous_subtype_val.rpow_const (fun t => Or.inl t.property.1.ne')).smul
      ((hc.mono hi).restrict)
  let B (j : Fin 3) := Real.sqrt (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) *
    ν ^ (-(1 / 4) : ℝ) * ‖v.val j.succ‖
  let W (j : Fin 3) := BoundedContinuousFunction.ofNormedAddCommGroup (G j) (hG j) (B j)
    (fun t => norm_weightedFreeHeatGradient_le hν t.property.1 j v)
  refine ⟨(V, W), ?_⟩
  change (V, W) ∈ restartPathGraph T
  simp only [restartPathGraph, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_comap]
  intro t j
  let t₀ : Set.Icc (0 : ℝ) T := ⟨t.val, t.property.1.le, t.property.2⟩
  change ⇑(t.val ^ (1 / 4 : ℝ) • (U t₀).val j.succ) =ᵐ[volume] ⇑(G j t)
  have he := projectedHeatGradientL3_ae hν t.property.1 j (v.val 0)
  rw [projectedHeat_eq_freeHeat hν t.property.1 v] at he
  have hu : U t₀ = wholeSpaceHeatH1Sigma hν.le t.property.1.le v := by
    simp only [U, t₀, max_eq_left t.property.1.le]
  rw [hu]
  simp only [G, projectedHeatGradientKernel, dif_pos t.property.1]
  exact (Lp.coeFn_smul _ _).trans ((he.symm.const_smul _).trans (Lp.coeFn_smul _ _).symm)

theorem freeHeatRestartPath_initial {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (v : PhysicalH1Sigma) :
    (freeHeatRestartPath hν T v).val.1 ⟨0, le_rfl, hT⟩ = v := by
  change wholeSpaceHeatH1Sigma hν.le (le_max_right (0 : ℝ) 0) v = v
  simpa only [max_self] using wholeSpaceHeatH1Sigma_zero hν.le v

set_option maxHeartbeats 800000 in
/-- A radius for the linear part independent of the chosen restart horizon. -/
theorem norm_freeHeatRestartPath_le {ν : ℝ} (hν : 0 < ν) (T : ℝ) (v : PhysicalH1Sigma) :
    ‖freeHeatRestartPath hν T v‖ ≤
      max 1 (Real.sqrt (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) *
        ν ^ (-(1 / 4) : ℝ)) * ‖v‖ := by
  let c := Real.sqrt (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) *
    ν ^ (-(1 / 4) : ℝ)
  let R := max 1 c * ‖v‖
  have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hν.le _)
  have hR : 0 ≤ R := mul_nonneg (hc.trans (le_max_right _ _)) (norm_nonneg _)
  let p := freeHeatRestartPath hν T v
  change max ‖p.val.1‖ ‖p.val.2‖ ≤ R
  apply max_le
  · apply (BoundedContinuousFunction.norm_le hR).mpr
    intro t
    exact (norm_wholeSpaceHeatH1Sigma_le hν.le (le_max_right t.val 0) v).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro j
    apply (BoundedContinuousFunction.norm_le hR).mpr
    intro t
    exact (norm_weightedFreeHeatGradient_le hν t.property.1 j v).trans
      (mul_le_mul (le_max_right 1 c) (PiLp.norm_apply_le v.val j.succ)
        (norm_nonneg _) (hc.trans (le_max_right _ _)))

/-- The factor t^(1/4) is already present in the stored derivative.
This is the weighted physical convection of two restart paths. -/
noncomputable def weightedRestartConvection {T : ℝ} (x y : PhysicalRestartPath T)
    (t : Set.Ioc (0 : ℝ) T) : SpatialL2 :=
  let t₀ : Set.Icc (0 : ℝ) T := ⟨t.val, t.property.1.le, t.property.2⟩
  ∑ j : Fin 3, convectionCoordinate j (physicalH1SigmaL6 (x.val.1 t₀)) (y.val.2 j t)

theorem continuous_weightedRestartConvection {T : ℝ} (x y : PhysicalRestartPath T) :
    Continuous (weightedRestartConvection x y) := by
  let i : Set.Ioc (0 : ℝ) T → Set.Icc (0 : ℝ) T :=
    fun t => ⟨t.val, t.property.1.le, t.property.2⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  apply continuous_finsetSum
  intro j _
  exact ((convectionCoordinate j).continuous.comp
    (physicalH1SigmaL6.continuous.comp (x.val.1.continuous.comp hi))).clm_apply (y.val.2 j).continuous

theorem norm_weightedRestartConvection_le {T : ℝ} (x y : PhysicalRestartPath T)
    (t : Set.Ioc (0 : ℝ) T) :
    ‖weightedRestartConvection x y t‖ ≤ 3 * ‖physicalH1SigmaL6‖ * ‖x‖ * ‖y‖ := by
  let t₀ : Set.Icc (0 : ℝ) T := ⟨t.val, t.property.1.le, t.property.2⟩
  have hx : ‖x.val.1 t₀‖ ≤ ‖x‖ := (x.val.1.norm_coe_le_norm t₀).trans (norm_fst_le x.val)
  have hy (j : Fin 3) : ‖y.val.2 j t‖ ≤ ‖y‖ :=
    ((y.val.2 j).norm_coe_le_norm t).trans ((norm_le_pi_norm y.val.2 j).trans (norm_snd_le y.val))
  have hu := (physicalH1SigmaL6.le_opNorm (x.val.1 t₀)).trans
    (mul_le_mul_of_nonneg_left hx physicalH1SigmaL6.opNorm_nonneg)
  change ‖∑ j, convectionCoordinate j (physicalH1SigmaL6 (x.val.1 t₀)) (y.val.2 j t)‖ ≤ _
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin 3, (‖physicalH1SigmaL6‖ * ‖x‖ * ‖y‖) := by
      apply Finset.sum_le_sum
      intro j _
      apply ((convectionCoordinate j).le_opNorm₂ _ _).trans
      exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _)
        (norm_convectionCoordinate_le_one j)).trans hu) (hy j) (norm_nonneg _) (by positivity)
    _ = _ := (show ∀ a b c : ℝ, (∑ _j : Fin 3, a*b*c) = 3*a*b*c by
      intros; rw [Fin.sum_univ_three]; ring) _ _ _

set_option maxHeartbeats 800000 in
/-- On the diagonal this is the local Lipschitz estimate for the actual
quadratic convection in the restart norm. -/
theorem norm_weightedRestartConvection_sub_le {T : ℝ} (x y : PhysicalRestartPath T)
    (t : Set.Ioc (0 : ℝ) T) :
    ‖weightedRestartConvection x x t - weightedRestartConvection y y t‖ ≤
      (3 * ‖physicalH1SigmaL6‖) * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  let t₀ : Set.Icc (0 : ℝ) T := ⟨t.val, t.property.1.le, t.property.2⟩
  have he : weightedRestartConvection x x t - weightedRestartConvection y y t =
      weightedRestartConvection (x - y) x t + weightedRestartConvection y (x - y) t := by
    change (∑ j, convectionCoordinate j (physicalH1SigmaL6 (x.val.1 t₀)) (x.val.2 j t)) -
      (∑ j, convectionCoordinate j (physicalH1SigmaL6 (y.val.1 t₀)) (y.val.2 j t)) =
      (∑ j, convectionCoordinate j (physicalH1SigmaL6 (x.val.1 t₀ - y.val.1 t₀)) (x.val.2 j t)) +
      (∑ j, convectionCoordinate j (physicalH1SigmaL6 (y.val.1 t₀)) (x.val.2 j t - y.val.2 j t))
    simp only [map_sub, ContinuousLinearMap.sub_apply, Finset.sum_sub_distrib]
    exact (sub_add_sub_cancel _ _ _).symm
  apply (congrArg (fun z : SpatialL2 => ‖z‖) he).le.trans
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_weightedRestartConvection_le (x - y) x t)
    (norm_weightedRestartConvection_le y (x - y) t)).trans_eq
  exact (show ∀ k a b d : ℝ, k*d*a + k*b*d = k*(a+b)*d by intros; ring) _ _ _ _

/-- Recover the unweighted L² convection on the restart interval. -/
noncomputable def restartConvection {T : ℝ} (x y : PhysicalRestartPath T) (s : ℝ) : SpatialL2 :=
  if hs : s ∈ Set.Ioc 0 T then s ^ (-(1 / 4) : ℝ) • weightedRestartConvection x y ⟨s, hs⟩ else 0

theorem continuousOn_restartConvection {T : ℝ} (x y : PhysicalRestartPath T) :
    ContinuousOn (restartConvection x y) (Set.Ioc 0 T) := by
  rw [continuousOn_iff_continuous_restrict]
  have hw : Continuous (fun t : Set.Ioc (0 : ℝ) T => t.val ^ (-(1 / 4) : ℝ)) :=
    continuous_subtype_val.rpow_const (fun t => Or.inl t.property.1.ne')
  change Continuous (fun t : Set.Ioc (0 : ℝ) T => restartConvection x y t.val)
  simpa only [restartConvection, dif_pos (Subtype.prop _)] using
    (show Continuous (fun t : Set.Ioc (0 : ℝ) T =>
        t.val ^ (-(1 / 4) : ℝ) • weightedRestartConvection x y t) from
      hw.smul (continuous_weightedRestartConvection x y))

theorem norm_restartConvection_sub_le {T : ℝ} (x y : PhysicalRestartPath T)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 T) :
    ‖restartConvection x x s - restartConvection y y s‖ ≤
      ((3 * ‖physicalH1SigmaL6‖) * (‖x‖ + ‖y‖) * ‖x - y‖) * s ^ (-(1 / 4) : ℝ) := by
  simp only [restartConvection, dif_pos hs, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
  rw [mul_comm _ (s ^ _)]
  exact mul_le_mul_of_nonneg_left (norm_weightedRestartConvection_sub_le x y ⟨s, hs⟩)
    (Real.rpow_nonneg hs.1.le _)

private theorem unweight_finite_field {s : ℝ} (hs : 0 < s) (F : Fin 3 → SpatialL2)
    (v : Fin 3 → Space → Space)
    (h : ∀ j, ⇑(F j) =ᵐ[volume] fun z => s ^ (1 / 4 : ℝ) • v j z) :
    ⇑(s ^ (-(1/4) : ℝ) • ∑ j, F j) =ᵐ[volume] fun z => ∑ j, v j z := by
  filter_upwards [Lp.coeFn_smul (s ^ (-(1 / 4) : ℝ)) (∑ j, F j),
    Lp.coeFn_finsetSum Finset.univ F, ae_all_iff.mpr h] with z h₁ h₂ h₃
  change _ = ∑ j, v j z
  have hadd : (∑ j, F j) z = ∑ j, F j z := h₂.trans (Finset.sum_apply _ _ _)
  have he : (∑ j, F j z) = s ^ (1/4 : ℝ) • ∑ j, v j z := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => h₃ j
  have hinv := inv_smul_smul₀ (Real.rpow_pos_of_pos hs (1/4 : ℝ)).ne' (∑ j, v j z)
  have hc : s ^ (-(1/4) : ℝ) • (s ^ (1/4 : ℝ) • ∑ j, v j z) = ∑ j, v j z := by
    simpa only [Real.rpow_neg hs.le] using hinv
  exact h₁.trans ((congrArg (s ^ (-(1/4) : ℝ) • ·) (hadd.trans he)).trans hc)

set_option maxHeartbeats 800000 in
/-- Unweighting the stored derivative recovers the ordinary physical
convection field, coordinate by coordinate, almost everywhere in space. -/
theorem restartConvection_ae {T : ℝ} (x y : PhysicalRestartPath T) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 T) :
    let s₀ : Set.Icc (0 : ℝ) T := ⟨s, hs.1.le, hs.2⟩
    ⇑(restartConvection x y s) =ᵐ[volume] fun z : Space => ∑ j : Fin 3,
      inner ℝ ((x.val.1 s₀).val 0 z) (coordinateVector j) • (y.val.1 s₀).val j.succ z := by
  let t : Set.Ioc (0 : ℝ) T := ⟨s, hs⟩
  let t₀ : Set.Icc (0 : ℝ) T := ⟨s, hs.1.le, hs.2⟩
  let F := fun j => convectionCoordinate j (physicalH1SigmaL6 (x.val.1 t₀)) (y.val.2 j t)
  have he (j : Fin 3) : ⇑(F j) =ᵐ[volume] fun z : Space => s ^ (1 / 4 : ℝ) •
      (inner ℝ ((x.val.1 t₀).val 0 z) (coordinateVector j) • (y.val.1 t₀).val j.succ z) := by
    filter_upwards [convectionCoordinate_ae j (physicalH1SigmaL6 (x.val.1 t₀)) (y.val.2 j t),
      physicalH1SigmaL6_ae (x.val.1 t₀), restartPath_compatible y t j,
      Lp.coeFn_smul (s ^ (1 / 4 : ℝ)) ((y.val.1 t₀).val j.succ)] with z hz hu hg hw
    exact hz.trans ((congrArg₂ (fun a b : Space => inner ℝ a (coordinateVector j) • b)
      hu (hg.symm.trans hw)).trans (smul_comm
        (inner ℝ ((x.val.1 t₀).val 0 z) (coordinateVector j)) (s ^ (1 / 4 : ℝ))
        ((y.val.1 t₀).val j.succ z)))
  let v (j : Fin 3) (z : Space) :=
    inner ℝ ((x.val.1 t₀).val 0 z) (coordinateVector j) • (y.val.1 t₀).val j.succ z
  have hval : restartConvection x y s = s ^ (-(1/4) : ℝ) • ∑ j, F j := dif_pos hs
  exact (congrArg (fun a : SpatialL2 => ⇑a =ᵐ[volume] fun z => ∑ j, v j z) hval).mpr
    (unweight_finite_field hs.1 F v he)

theorem norm_restartConvection_le {T : ℝ} (x y : PhysicalRestartPath T)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 T) :
    ‖restartConvection x y s‖ ≤ (3 * ‖physicalH1SigmaL6‖ * ‖x‖ * ‖y‖) *
      s ^ (-(1 / 4) : ℝ) := by
  simp only [restartConvection, dif_pos hs, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
  apply le_trans _ (mul_comm (s ^ (-(1/4) : ℝ)) _).le
  exact mul_le_mul_of_nonneg_left (norm_weightedRestartConvection_le x y ⟨s, hs⟩)
    (Real.rpow_nonneg hs.1.le _)

set_option maxHeartbeats 800000 in
/-- The physical convection is square integrable in time with values in
spatial L². Its squared forcing integral tends to zero with the horizon. -/
theorem restartConvection_time_L2 {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (x y : PhysicalRestartPath T) :
    let M := 3 * ‖physicalH1SigmaL6‖ * ‖x‖ * ‖y‖
    MemLp (restartConvection x y) 2 (volume.restrict (Set.Ioc 0 t)) ∧
      (∫ s in (0 : ℝ)..t, ‖restartConvection x y s‖ ^ 2) ≤ 2 * M^2 * Real.sqrt t := by
  let M := 3 * ‖physicalH1SigmaL6‖ * ‖x‖ * ‖y‖
  let f := restartConvection x y
  let b := fun s : ℝ => M^2 * s^(-(1/2) : ℝ)
  have hs : Set.Ioc 0 t ⊆ Set.Ioc 0 T := fun s h => ⟨h.1, h.2.trans htT⟩
  have hm : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 t)) :=
    ((continuousOn_restartConvection x y).mono hs).aestronglyMeasurable_of_isSeparable
      measurableSet_Ioc (.of_separableSpace _)
  have hp : IntervalIntegrable (fun s : ℝ => s^(-(1/2) : ℝ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hb : IntervalIntegrable b volume 0 t := hp.const_mul _
  have bound : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), ‖f s‖^2 ≤ b s := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards with s h
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_restartConvection_le x y (hs h)) 2).trans_eq
    change (M * s^(-(1/4) : ℝ))^2 = M^2 * s^(-(1/2) : ℝ)
    rw [mul_pow, ← Real.rpow_mul_natCast h.1.le (-(1/4) : ℝ) 2]
    norm_num
  have hi : Integrable (fun s => ‖f s‖^2) (volume.restrict (Set.Ioc 0 t)) := by
    apply hb.1.mono' (hm.norm.pow 2)
    filter_upwards [bound] with s h
    change ‖(‖f s‖ ^ 2 : ℝ)‖ ≤ b s
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f s‖)]
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hi, ?_⟩
  change (∫ s in (0 : ℝ)..t, ‖f s‖^2) ≤ 2 * M^2 * Real.sqrt t
  calc
    _ ≤ ∫ s in (0 : ℝ)..t, b s := by
      simpa only [intervalIntegral.integral_of_le ht] using integral_mono_ae hi hb.1 bound
    _ = _ := by
      dsimp only [b]
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
        show -(1/2 : ℝ) + 1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        Real.sqrt_zero, sub_zero]
      ring

/-- The nonlinear Duhamel term of a physical restart path at elapsed time t. -/
noncomputable def restartDuhamel {ν T : ℝ} (hν : 0 < ν) (x : PhysicalRestartPath T) (t : ℝ) :
    PhysicalH1Sigma :=
  ∫ r in (0 : ℝ)..t, projectedWholeSpaceHeatKernel hν r (restartConvection x x (t - r))

theorem restartDuhamel_zero_path {ν T : ℝ} (hν : 0 < ν) (t : ℝ) :
    restartDuhamel hν (0 : PhysicalRestartPath T) t = 0 := by
  have hf (s : ℝ) : restartConvection (0 : PhysicalRestartPath T) 0 s = 0 := by
    by_cases hs : s ∈ Set.Ioc 0 T
    · rw [restartConvection, dif_pos hs]
      have hw : weightedRestartConvection (0 : PhysicalRestartPath T) 0 ⟨s, hs⟩ = 0 := by
        change (∑ j : Fin 3, convectionCoordinate j (physicalH1SigmaL6 0)
          (0 : Lp Space 3 (volume : Measure Space))) = 0
        simp only [map_zero, Finset.sum_const_zero]
      rw [hw, smul_zero]
    · simp only [restartConvection, dif_neg hs]
  simp only [restartDuhamel, hf, map_zero, intervalIntegral.integral_zero]

/-- Pointwise H¹ and weighted derivative bounds for the integrated field,
in terms of the size M of its L² forcing. -/
def DuhamelBounds (ν t M : ℝ) (w : PhysicalH1Sigma) : Prop :=
  let B := fun p : ℝ => ∫ z in (0 : ℝ)..1, z ^ p * (1 - z) ^ (-(1 / 4) : ℝ)
  let C : ℝ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
  ‖w‖ ≤ M * (t ^ (3 / 4 : ℝ) * B 0 + (3 * (Real.sqrt ν)⁻¹) * t ^ (1 / 4 : ℝ) * B (-(1/2))) ∧
  ∀ j : Fin 3, MemLp (⇑(w.val j.succ)) 3 volume ∧
    t ^ (1 / 4 : ℝ) * (eLpNorm (w.val j.succ) 3 volume).toReal ≤
      t ^ (1 / 4 : ℝ) * (((Real.sqrt (3 * C) * (ν / 2) ^ (-(3 / 4) : ℝ)) * M) * B (-(3/4)))

private theorem duhamelBounds_of_force {ν t M : ℝ} (hν : 0 < ν) (ht : 0 < t) (f : ℝ → SpatialL2)
    (hf : ContinuousOn f (Set.Ioo 0 t)) (hM : ∀ s ∈ Set.Ioo 0 t, ‖f s‖ ≤ M * s ^ (-(1/4) : ℝ)) :
    DuhamelBounds ν t M (∫ r in (0 : ℝ)..t, projectedWholeSpaceHeatKernel hν r (f (t-r))) := by
  refine ⟨(projectedWholeSpaceHeat_weighted_duhamel hν ht hf hM).2, ?_⟩
  intro j
  have hae := projectedHeatGradient_weighted_duhamel_ae hν ht j hf hM
  let g := ∫ r in (0 : ℝ)..t, projectedHeatGradientKernel hν j r (f (t - r))
  refine ⟨(memLp_congr_ae hae).mpr (Lp.memLp g), mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)⟩
  have he := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 3) hae)
  exact (he.trans (Lp.norm_def g).symm).le.trans (projectedHeatGradient_weighted_duhamel hν ht j hf hM).2

/-- The nonlinear correction starts at zero in the physical H¹ topology. -/
theorem continuousWithinAt_restartDuhamel_zero {ν T : ℝ} (hν : 0 < ν)
    (x : PhysicalRestartPath T) :
    ContinuousWithinAt (restartDuhamel (T := T) hν x) (Set.Icc 0 T) 0 := by
  let M := 3 * ‖physicalH1SigmaL6‖ * ‖x‖ * ‖x‖
  let B := fun p : ℝ => ∫ z in (0 : ℝ)..1, z ^ p * (1 - z) ^ (-(1 / 4) : ℝ)
  let b := fun t : ℝ => M * (t ^ (3 / 4 : ℝ) * B 0 +
    (3 * (Real.sqrt ν)⁻¹) * t ^ (1 / 4 : ℝ) * B (-(1/2)))
  have hb : ContinuousAt b 0 := by dsimp only [b]; fun_prop (disch := norm_num)
  have he : b 0 = 0 := by norm_num [b, Real.zero_rpow]
  have hz : restartDuhamel hν x 0 = 0 := intervalIntegral.integral_same
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    (hb.eventually_lt continuousAt_const (he.trans_lt hε))
  refine ⟨δ, hδ, ?_⟩
  intro t ht hdist
  rw [hz, dist_zero_right]
  rcases eq_or_lt_of_le ht.1 with h | hp
  · simpa only [← h, hz, norm_zero] using hε
  have hs : Set.Ioo 0 t ⊆ Set.Ioc 0 T := fun _ h => ⟨h.1, h.2.le.trans ht.2⟩
  exact ((projectedWholeSpaceHeat_weighted_duhamel hν hp
    ((continuousOn_restartConvection x x).mono hs)
    (fun s h => norm_restartConvection_le x x (hs h))).2).trans_lt (hd hdist)

private theorem heat_integral_sub {ν t : ℝ} (hν : 0 < ν) (p q : ℝ → SpatialL2)
    (hp : IntervalIntegrable (fun r => projectedWholeSpaceHeatKernel hν r (p (t-r))) volume 0 t)
    (hq : IntervalIntegrable (fun r => projectedWholeSpaceHeatKernel hν r (q (t-r))) volume 0 t) :
    (∫ r in (0 : ℝ)..t, projectedWholeSpaceHeatKernel hν r (p (t-r))) -
      (∫ r in (0 : ℝ)..t, projectedWholeSpaceHeatKernel hν r (q (t-r))) =
      ∫ r in (0 : ℝ)..t, projectedWholeSpaceHeatKernel hν r (p (t-r) - q (t-r)) := by
  simp only [map_sub, intervalIntegral.integral_sub hp hq]

set_option maxHeartbeats 800000 in
/-- The actual difference of two nonlinear Duhamel fields obeys the
H¹ and weighted L³ gradient estimates on every subwindow of the path. -/
theorem restartDuhamel_sub_bounds {ν T t : ℝ} (hν : 0 < ν) (ht : 0 < t) (htT : t ≤ T)
    (x y : PhysicalRestartPath T) :
    DuhamelBounds ν t ((3 * ‖physicalH1SigmaL6‖) * (‖x‖ + ‖y‖) * ‖x - y‖)
      (restartDuhamel (T := T) hν x t - restartDuhamel (T := T) hν y t) := by
  let f := fun s => restartConvection x x s - restartConvection y y s
  have hs : Set.Ioo 0 t ⊆ Set.Ioc 0 T := fun _ h => ⟨h.1, h.2.le.trans htT⟩
  have hc (z : PhysicalRestartPath T) := (continuousOn_restartConvection z z).mono hs
  have hf : ContinuousOn f (Set.Ioo 0 t) := (hc x).sub (hc y)
  have hM := fun s (h : s ∈ Set.Ioo 0 t) => norm_restartConvection_sub_le x y (hs h)
  let K := projectedWholeSpaceHeatKernel hν
  have hi (z : PhysicalRestartPath T) : IntervalIntegrable
      (fun r => K r (restartConvection z z (t - r))) volume 0 t :=
    (projectedWholeSpaceHeat_weighted_duhamel hν ht (hc z)
      (fun s h => norm_restartConvection_le z z (hs h))).1
  have he := heat_integral_sub hν (restartConvection x x) (restartConvection y y) (hi x) (hi y)
  exact (congrArg (DuhamelBounds _ _ _) he).mpr (duhamelBounds_of_force hν ht f hf hM)

private theorem small_quarter_power_window (L a b c : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Set.Ioc (0 : ℝ) T,
      L * (t ^ (3 / 4 : ℝ) * a + t ^ (1 / 4 : ℝ) * b) < 1 / 2 ∧
        L * (t ^ (1 / 4 : ℝ) * c) < 1 / 2 := by
  let k := fun t : ℝ => max (L * (t ^ (3 / 4 : ℝ) * a + t ^ (1 / 4 : ℝ) * b))
    (L * (t ^ (1 / 4 : ℝ) * c))
  have hc : ContinuousAt k 0 := by dsimp [k]; fun_prop (disch := norm_num)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), k t < 1 / 2 :=
    hc.eventually_lt continuousAt_const (by norm_num [k, Real.zero_rpow])
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ / 2, half_pos hδ, fun t ht => max_lt_iff.mp (hsmall ?_)⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
  linarith [ht.2]

private theorem half_response_coefficients {K R X Y d u v a b c e : ℝ}
    (hK : 0 ≤ K) (hX : X ≤ R) (hY : Y ≤ R) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (A : ℝ) (hA : 0 ≤ A)
    (h₁ : (K * (R+R)) * (v*a + u*(b*c)) < 1 / 2)
    (h₂ : (K * (R+R)) * (u*(A*e)) < 1 / 2) :
    (K * (X+Y) * d) * (v*a + b*u*c) ≤ (1/2) * d ∧
    u * ((A * (K * (X+Y) * d)) * e) ≤ (1/2) * d := by
  have hm := mul_le_mul_of_nonneg_left (add_le_add hX hY) hK
  constructor
  · calc
      _ = ((K * (X+Y)) * (v*a + u*(b*c))) * d := by ring
      _ ≤ ((K * (R+R)) * (v*a + u*(b*c))) * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity)) hd
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁.le hd
  · calc
      _ = ((K * (X+Y)) * (u*(A*e))) * d := by ring
      _ ≤ ((K * (R+R)) * (u*(A*e))) * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity)) hd
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂.le hd

private theorem duhamelBounds_half_window {ν : ℝ} (hν : 0 < ν) (K R : ℝ) (hK : 0 ≤ K) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ X Y d : ℝ, X ≤ R → Y ≤ R → 0 ≤ d →
      ∀ w : PhysicalH1Sigma, DuhamelBounds ν t (K * (X + Y) * d) w →
        ‖w‖ ≤ (1/2 : ℝ) * d ∧ ∀ j : Fin 3,
          t ^ (1 / 4 : ℝ) * (eLpNorm (w.val j.succ) 3 volume).toReal ≤ (1/2 : ℝ) * d := by
  let B := fun p : ℝ => ∫ z in (0 : ℝ)..1, z ^ p * (1 - z) ^ (-(1 / 4) : ℝ)
  let A := Real.sqrt (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) *
    (ν / 2) ^ (-(3 / 4) : ℝ)
  have hb (p : ℝ) : 0 ≤ B p := intervalIntegral.integral_nonneg (a := 0) (b := 1) zero_le_one
    (fun z hz => mul_nonneg (Real.rpow_nonneg hz.1 p) (Real.rpow_nonneg (sub_nonneg.mpr hz.2) _))
  obtain ⟨T, hT, hs⟩ := small_quarter_power_window (K*(R+R)) (B 0)
    ((3 * (Real.sqrt ν)⁻¹) * B (-(1/2))) (A * B (-(3/4)))
  refine ⟨T, hT, ?_⟩
  intro t ht X Y d hX hY hd w hw
  have h := half_response_coefficients hK hX hY hd
    (Real.rpow_nonneg ht.1.le (1/4 : ℝ)) (Real.rpow_nonneg ht.1.le (3/4 : ℝ))
    (hb 0) (by positivity : 0 ≤ 3 * (Real.sqrt ν)⁻¹) (hb (-(1/2))) (hb (-(3/4)))
    A (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (half_pos hν).le _)) (hs t ht).1 (hs t ht).2
  exact ⟨hw.1.trans h.1, fun j => (hw.2 j).2.trans h.2⟩

/-- The uniform one-half bound, quantified over paths on this fixed window. -/
def RestartDuhamelHalfBound {ν : ℝ} (hν : 0 < ν) (R T : ℝ) : Prop :=
  ∀ x y : PhysicalRestartPath T, ‖x‖ ≤ R → ‖y‖ ≤ R →
  ∀ (t : ℝ), t ∈ Set.Ioc 0 T →
    let w := restartDuhamel (T := T) hν x t - restartDuhamel (T := T) hν y t
    ‖w‖ ≤ (1/2 : ℝ) * ‖x-y‖ ∧ ∀ j : Fin 3,
      t ^ (1 / 4 : ℝ) * (eLpNorm (w.val j.succ) 3 volume).toReal ≤ (1/2 : ℝ) * ‖x-y‖

set_option maxHeartbeats 800000 in
/-- On each bounded ball there is a positive common horizon where the
Duhamel difference is at most half the path distance in each component. -/
theorem exists_restartDuhamel_half_bound {ν : ℝ} (hν : 0 < ν) (R : ℝ) :
    ∃ T : ℝ, 0 < T ∧ RestartDuhamelHalfBound hν R T := by
  have hop : 0 ≤ 3 * ‖physicalH1SigmaL6‖ := mul_nonneg (by norm_num) physicalH1SigmaL6.opNorm_nonneg
  obtain ⟨T, hT, h⟩ := duhamelBounds_half_window hν (3 * ‖physicalH1SigmaL6‖) R hop
  refine ⟨T, hT, ?_⟩
  intro x y hx hy t ht
  exact h t ht ‖x‖ ‖y‖ ‖x-y‖ hx hy (norm_nonneg (x-y))
    (restartDuhamel (T := T) hν x t - restartDuhamel (T := T) hν y t)
    (restartDuhamel_sub_bounds (T := T) (t := t) hν ht.1 ht.2 x y)

end MethbokeAddon.QuasiFeffermanA
