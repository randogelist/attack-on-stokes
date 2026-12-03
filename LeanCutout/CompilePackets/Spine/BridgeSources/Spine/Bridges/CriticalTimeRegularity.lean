import Spine.Bridges.CriticalGraphOrbit
import Spine.Bridges.GraphReadout
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

namespace AttackOnStokes.Bridges.CriticalTimeRegularity

open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalMetric CriticalSmoothingTrace CriticalEndpoint
open scoped ENNReal Interval Topology ContDiff ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 750000

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (b : Bool) {T ν : ℝ} (hT : 0 < T)

private theorem even_mem (g : Ω → ℝ) (even : ∀ ξ, g (M.reflect ξ) = g ξ)
    (u : H M) (w : Field M) (eq : ⇑w =ᵐ[M.μ] fun ξ => g ξ • u.val ξ) : w ∈ solenoidal M := by
  filter_upwards [u.property,eq,M.reflect_ae eq] with ξ h he hr
  constructor
  · intro i
    rw [he,hr,even]
    simp [h.1 i,Complex.real_smul]
  · rw [he]
    simp only [PiLp.smul_apply,Complex.real_smul]
    simp_rw [mul_left_comm (↑(M.coord ξ _) : ℂ) (↑(g ξ) : ℂ),← Finset.mul_sum,h.2,mul_zero]

private theorem lower_scalar (ξ : Ω) : (lower M).g ξ *
    ((if b then 1 else 0) + (physical M b).ρ ξ ^ 2) = Real.sqrt (M.m ξ) := by
  change (Real.sqrt (M.m ξ))⁻¹ * (_ + (Real.sqrt (wave M b ξ)) ^ 2) = _
  rw [Real.sq_sqrt (wave_nonneg M b ξ)]
  have hw : (if b then (1:ℝ) else 0) + wave M b ξ = M.m ξ := by
    change _ + (M.m ξ - (if b then 1 else 0)) = _
    ring
  rw [hw]
  have pos := Real.sqrt_pos.mpr (zero_lt_one.trans_le (M.one_le ξ))
  field_simp [pos.ne']
  nlinarith [Real.sq_sqrt (zero_le_one.trans (M.one_le ξ))]

/-- A continuous second radial derivative of the native trace gives a continuous high
coordinate, even at times where the original Bochner representative is exceptional. -/
theorem continuousHighOn {δ : ℝ} (hd : 0 ≤ δ) (p : Slab M T) (w : Icc δ T → Field M) (cw : Continuous w)
    (hw : ∀ t, ⇑(w t) =ᵐ[M.μ] fun ξ => (physical M b).ρ ξ^2 • (trace M hT p t).val ξ) :
    ∃ u : ℝ → H M, ContinuousOn u (Icc δ T) ∧ u =ᵐ[volume.restrict (Icc δ T)] p.1.2.1 ∧
      ∀ t ∈ Icc δ T, ⇑(u t).val =ᵐ[M.μ] modes (trace M hT p t) := by
  let z (t : Icc δ T) : H M := ⟨w t,even_mem M _ (fun ξ => congrArg (·^2) ((physical M b).even ξ)) _ _ (hw t)⟩
  have cz : Continuous z := cw.subtype_mk _
  let a : ℝ := if b then 1 else 0
  let Ht (t : Icc δ T) := (J M) (a • trace M hT p t + z t)
  have cp := continuousOn_iff_continuous_domRestrict.mp ((StokesEvaluation.trace_cont (scale M) hT p).mono (Icc_subset_Icc_left hd))
  have cp' : Continuous (fun t : Icc δ T => trace M hT p t) := cp
  have cHt : Continuous Ht := (J M).continuous.comp (cp'.const_smul a |>.add cz)
  let u (t : ℝ) : H M := if ht : t ∈ Icc δ T then Ht ⟨t,ht⟩ else 0
  have hu {t : ℝ} (ht : t ∈ Icc δ T) : u t = Ht ⟨t,ht⟩ := dif_pos ht
  have cu : ContinuousOn u (Icc δ T) := continuousOn_iff_continuous_domRestrict.mpr
    (cHt.congr fun t => (hu t.property).symm)
  have rep (t : ℝ) (ht : t ∈ Icc δ T) : ⇑(u t).val =ᵐ[M.μ] modes (trace M hT p t) := by
    rw [hu ht]
    let v := trace M hT p t
    let r : Icc δ T := ⟨t,ht⟩
    filter_upwards [multiplier_ae M (lower M) (a • v + z r),
      Lp.coeFn_add (a • v.val) (z r).val,Lp.coeFn_smul a v.val,hw r] with ξ h₁ h₂ h₃ h₄
    change (J M (a • v + z r)).val ξ = Real.sqrt (M.m ξ) • v.val ξ
    change (z r).val ξ = (physical M b).ρ ξ^2 • v.val ξ at h₄
    change (a • v + z r).val ξ = (a • v.val) ξ + (z r).val ξ at h₂
    change (a • v.val) ξ = a • v.val ξ at h₃
    rw [h₁,h₂,h₃,h₄,← add_smul,smul_smul,lower_scalar M b]
  refine ⟨u,cu,?_,rep⟩
  filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc_left hd) le_rfl) (modes_ae hT p),
    ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=δ) (b:=T))] with t he ht
  exact Subtype.ext (Lp.ext ((rep t ht).trans he))

/-- A continuous second radial derivative of the native trace gives a continuous high
coordinate, even at times where the original Bochner representative is exceptional. -/
theorem continuousHigh (p : Slab M T) (w : Icc (0:ℝ) T → Field M) (cw : Continuous w)
    (hw : ∀ t, ⇑(w t) =ᵐ[M.μ] fun ξ => (physical M b).ρ ξ^2 • (trace M hT p t).val ξ) :
    ∃ u : ℝ → H M, ContinuousOn u (Icc 0 T) ∧ u =ᵐ[volume.restrict (Icc 0 T)] p.1.2.1 ∧
      ∀ t ∈ Icc 0 T, ⇑(u t).val =ᵐ[M.μ] modes (trace M hT p t) :=
  continuousHighOn M b hT le_rfl p w cw hw

/-- The continuous native velocity rate in order s−1, evaluated on the genuine
high coordinate and its middle interpolation. -/
def rate (B : H M →L[ℝ] H M →L[ℝ] H M) (ν : ℝ) (u : H M) :=
  -(B (SpectralInterpolation.middle M u) (SpectralInterpolation.middle M u)) - ν • D M b u

theorem rate_cont (B : H M →L[ℝ] H M →L[ℝ] H M) (ν : ℝ) : Continuous (rate M b B ν) := by
  unfold rate
  fun_prop

theorem rate_ae (B : H M →L[ℝ] H M →L[ℝ] H M) (hν : 0 < ν)
    (p : Slab M T) (sol : solves M b (-B) hT hν p) (u : ℝ → H M)
    (hu : u =ᵐ[volume.restrict (Icc 0 T)] p.1.2.1) :
    (fun t => rate M b B ν (u t)) =ᵐ[volume.restrict (Icc 0 T)] p.1.2.2 := by
  filter_upwards [(solves_iff M b (-B) hT hν p).mp sol,hu] with t hs he
  rw [he]
  exact (eq_sub_of_add_eq hs).symm

/-- Differentiate the actual graph primitive against its continuous nonlinear rate;
this holds up to each endpoint in the appropriate one-sided sense. -/
theorem timeDerivOn {δ : ℝ} (hd : 0 ≤ δ) (hlt : δ < T) (B : H M →L[ℝ] H M →L[ℝ] H M) (hν : 0 < ν)
    (p : Slab M T) (sol : solves M b (-B) hT hν p) (u : ℝ → H M) (cu : ContinuousOn u (Icc δ T))
    (hu : u =ᵐ[volume.restrict (Icc δ T)] p.1.2.1) :
    ∀ t ∈ Icc δ T, HasDerivWithinAt (fun r => J M (trace M hT p r)) (rate M b B ν (u t)) (Icc δ T) t := by
  let v t := J M (trace M hT p t)
  let f t := rate M b B ν (u t)
  have cf : ContinuousOn f (Icc δ T) := (rate_cont M b B ν).comp_continuousOn cu
  have ae : f =ᵐ[volume.restrict (Icc δ T)] p.1.2.2 := by
    have eq := ae_mono (Measure.restrict_mono (Icc_subset_Icc_left hd) le_rfl) ((solves_iff M b (-B) hT hν p).mp sol)
    filter_upwards [eq,hu] with t hs he
    unfold f
    rw [he]
    exact (eq_sub_of_add_eq hs).symm
  have wholeInt : IntegrableOn (fun z => p.1.2.2 z) (Icc 0 T) volume := (Lp.memLp p.1.2.2).integrable (by norm_num)
  have hi {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ T) :
      IntervalIntegrable (fun z => p.1.2.2 z) volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr
      (wholeInt.mono_set (Icc_subset_Icc hl hr))
  apply GraphReadout.derivativeOfZeroResidual hlt v f cf (0:ℝ) rfl (fun _ _ => 0) (fun _ => rfl)
  intro t ht
  have base : v δ = J M p.1.1 + ∫ z in 0..δ, p.1.2.2 z :=
    StokesEvaluation.trace_primitive (scale M) hT p δ ⟨hd,hlt.le⟩
  have whole : v t = J M p.1.1 + ∫ z in 0..t, p.1.2.2 z :=
    StokesEvaluation.trace_primitive (scale M) hT p t ⟨hd.trans ht.1,ht.2⟩
  have join := intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hd hlt.le) (hi hd ht.1 ht.2)
  have changeRate : (∫ z in δ..t, p.1.2.2 z) = ∫ z in δ..t, f z := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    exact ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl) ae.symm
  calc
    v t = J M p.1.1 + ((∫ z in 0..δ, p.1.2.2 z) + ∫ z in δ..t, p.1.2.2 z) := whole.trans (congrArg (J M p.1.1 + ·) join.symm)
    _ = v δ + (∫ z in δ..t, f z) + 0 := by rw [← add_assoc,← base,changeRate,add_zero]

/-- Differentiate the actual graph primitive against its continuous nonlinear rate;
this holds up to each endpoint in the appropriate one-sided sense. -/
theorem timeDeriv (B : H M →L[ℝ] H M →L[ℝ] H M) (hν : 0 < ν)
    (p : Slab M T) (sol : solves M b (-B) hT hν p) (u : ℝ → H M) (cu : ContinuousOn u (Icc 0 T))
    (hu : u =ᵐ[volume.restrict (Icc 0 T)] p.1.2.1) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => J M (trace M hT p r)) (rate M b B ν (u t)) (Icc 0 T) t :=
  timeDerivOn M b hT le_rfl hT B hν p sol u cu hu

/-- Observation of the native Hilbert chart by a square-integrable complex kernel.
In particular each finite-frequency cutoff of weighted physical synthesis is bounded. -/
def observe (k : Lp ℂ 2 M.μ) : H M →L[ℝ] Velocity d :=
  L1.integralCLM.comp (((ContinuousLinearMap.lsmul ℝ ℂ (E:=Velocity d)).holderL M.μ 2 2 1 k).comp
    (solenoidal M).subtypeL)

theorem observe_apply (k : Lp ℂ 2 M.μ) (v : H M) :
    observe M k v = ∫ ξ, k ξ • v.val ξ ∂M.μ := by
  let L := ContinuousLinearMap.lsmul ℝ ℂ (E:=Velocity d)
  let f := L.holderL M.μ 2 2 1 k v.val
  change L1.integralCLM f = _
  rw [← L1.integral_eq,L1.integral_eq_integral]
  exact integral_congr_ae (L.coeFn_holder (r:=1) k v.val)

/-- Strong temporal differentiation of the untruncated observable. Cutoff velocity
values need only converge pointwise; uniform control is required on the rate tails. -/
theorem observationLimitOn {δ : ℝ} (hd : 0 ≤ δ) (hlt : δ < T) (B : H M →L[ℝ] H M →L[ℝ] H M) (hν : 0 < ν)
    (p : Slab M T) (sol : solves M b (-B) hT hν p) (u : ℝ → H M) (cu : ContinuousOn u (Icc δ T))
    (hu : u =ᵐ[volume.restrict (Icc δ T)] p.1.2.1) (k : ℕ → Lp ℂ 2 M.μ) (v r : ℝ → Velocity d)
    (hv : ∀ t ∈ Ioo δ T, Tendsto (fun n => ∫ ξ, k n ξ • (J M (trace M hT p t)).val ξ ∂M.μ) atTop (𝓝 (v t)))
    (hr : TendstoUniformlyOn (fun n t => ∫ ξ, k n ξ • (rate M b B ν (u t)).val ξ ∂M.μ) r atTop (Ioo δ T)) :
    ∀ t ∈ Ioo δ T, HasDerivAt v (r t) t := by
  intro τ hτ
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hr _ hv hτ
  exact Eventually.of_forall fun n t ht => by
    have H := (timeDerivOn M b hT hd hlt B hν p sol u cu hu t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    simpa only [Function.comp_def,observe_apply] using (observe M (k n)).hasFDerivAt.comp_hasDerivAt t H

/-- Strong temporal differentiation of the untruncated observable. Cutoff velocity
values need only converge pointwise; uniform control is required on the rate tails. -/
theorem observationLimit (B : H M →L[ℝ] H M →L[ℝ] H M) (hν : 0 < ν)
    (p : Slab M T) (sol : solves M b (-B) hT hν p) (u : ℝ → H M) (cu : ContinuousOn u (Icc 0 T))
    (hu : u =ᵐ[volume.restrict (Icc 0 T)] p.1.2.1) (k : ℕ → Lp ℂ 2 M.μ) (v r : ℝ → Velocity d)
    (hv : ∀ t ∈ Ioo 0 T, Tendsto (fun n => ∫ ξ, k n ξ • (J M (trace M hT p t)).val ξ ∂M.μ) atTop (𝓝 (v t)))
    (hr : TendstoUniformlyOn (fun n t => ∫ ξ, k n ξ • (rate M b B ν (u t)).val ξ ∂M.μ) r atTop (Ioo 0 T)) :
    ∀ t ∈ Ioo 0 T, HasDerivAt v (r t) t :=
  observationLimitOn M b hT le_rfl hT B hν p sol u cu hu k v r hv hr

#print axioms observationLimit

#print axioms continuousHigh
#print axioms timeDeriv
end
end AttackOnStokes.Bridges.CriticalTimeRegularity
