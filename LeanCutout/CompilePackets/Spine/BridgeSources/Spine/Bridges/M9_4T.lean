import Spine.Bridges.PeriodicClassical
import NavierStokes.R3.ScalarEnergyBound
import MethbokeAddon.FDSN.Contracts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Spine.Bridges.Prelude

/-! # M9.4T · FDSN_PERIODIC_THREE_DIMENSIONAL_SEED_ADAPTER

Scope. Use the accepted periodic_corollary at upstream f9e8bc5, including its
compressed-candidate periodization when the support gap at time zero is needed. Match the
receiving FDSN.Seed contract at fb78468. Both source declarations are specific to three physical
dimensions.

Registered identity. For ν>0 the selected periodic witness yields FDSN.Seed(ν,1,u,p,f), u(0)=0,
and excludes GlobalSmoothSolution(ν,f) for that same f.

Proof status in the dossier. Derived on the registered inputs. Paper adapter uses the specific
compressed construction for the positive support gap. Transporting its actual derivatives,
measures and predicates from Lean 4.34.0-rc2 to the receiving 4.33.0 foundation still needs
verification.

Dossier: endpoints/subspines/M9.4T.md
-/

namespace AttackOnStokes.Bridges.M9_4T

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (W : Type*) where
  source : ℝ → W → Prop
  seed : ℝ → W → Prop
  fromRest : W → Prop
  finiteEnergy : W → Prop
  finiteDissipation : W → Prop
  coreGrowth : W → Prop
  positiveForceGap : W → Prop
  globalPeriodicSmoothCompetitor : ℝ → W → Prop

variable {W : Type*} (ctx : Context W)

/-- Select the periodic witness with a genuine positive gap in its forcing. Inputs:
periodic_corollary, force_support, of_compact_candidate, periodize_eq_zero_of_timeSlice. -/
def step1 : Prop :=
  ∀ nu : ℝ, 0 < nu → ∃ w, ctx.source nu w ∧ ctx.positiveForceGap w

/-- The receiving seed has the required equation and trace at time zero. Inputs: S1,
theorem_1_1_with_initial_rest, compressedCandidate, periodize_eq_zero_of_timeSlice,
timeDerivative. -/
def step2 : Prop :=
  ∀ nu w, ctx.source nu w → ctx.seed nu w ∧ ctx.fromRest w

/-- The periodic energy fields are finite through the singular endpoint. Inputs: S2,
cubeIntegral_transport_energy_zero, cubeIntegral_pressure_energy_zero,
cubeIntegral_laplacian_energy, Seed. -/
def step3 : Prop :=
  ∀ nu w, ctx.source nu w → ctx.finiteEnergy w ∧ ctx.finiteDissipation w ∧ ctx.fromRest w

/-- The selected witness retains cofinal speed growth and the periodic competitor exclusion. Inputs:
S1, exists_cube_representative, CandidateProperties.no_global_solution. -/
def step4 : Prop :=
  ∀ nu : ℝ, 0 < nu → ∃ w, ctx.source nu w ∧ ctx.seed nu w ∧ ctx.fromRest w ∧ ctx.finiteEnergy w ∧
    ctx.finiteDissipation w ∧ ctx.coreGrowth w ∧ ctx.positiveForceGap w ∧ ¬
    ctx.globalPeriodicSmoothCompetitor nu w

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step4 ctx

end

noncomputable section
open Set MeasureTheory Filter PeriodicClassical
open scoped ContDiff Topology InnerProductSpace Interval
variable {k : ℕ}

private theorem forced_balance {u f : Velocity k} {p : Pressure k} {ν t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x))) (hp : ContDiff ℝ ∞ (fun x => p (t,x)))
    (hf : Continuous (fun x => f (t,x))) (hpu : UnitPeriods (fun x => u (t,x)))
    (hpp : UnitPeriods (fun x => p (t,x))) (hdiv : ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ x, navierStokesResidual ν u p t x = f (t,x)) :
    energyRate u 0 t + 2 * ν * dissipation u t =
      2 * cubeIntegral (fun x => ⟪u (t,x),f (t,x)⟫_ℝ) := by
  have he (x : DomainSpace k) :
      temporalDerivative u t x = ν • spatialLaplacian u t x - advection u t x -
        pressureGradient p t x + f (t,x) := by
    rw [← hNS]
    unfold navierStokesResidual
    abel
  have hL := (continuous_const (y := ν)).fun_mul (hu.inner ℝ (spatialLaplacian_contDiff hu)).continuous
  have hT := (hu.inner ℝ ((hu.fderiv_right (m := ∞) (by simp)).clm_apply hu)).continuous
  have hP := (hu.inner ℝ (pressureGradient_contDiff hp)).continuous
  have hF : Continuous (fun x => ⟪u (t,x),f (t,x)⟫_ℝ) := hu.continuous.inner hf
  unfold energyRate
  simp only [sub_zero, cubeIntegral_const_mul]
  simp_rw [he, inner_add_right, inner_sub_right, real_inner_smul_right]
  change 2*cubeIntegral (fun x => ν * ⟪u (t,x), spatialLaplacian u t x⟫_ℝ -
    ⟪u (t,x),fderiv ℝ (fun y => u (t,y)) x (u (t,x))⟫_ℝ -
    ⟪u (t,x),pressureGradient p t x⟫_ℝ + ⟪u (t,x),f (t,x)⟫_ℝ) + _ = _
  rw [cubeIntegral_add ((hL.fun_sub hT).fun_sub hP) hF, cubeIntegral_sub (hL.fun_sub hT) hP,
    cubeIntegral_sub hL hT,cubeIntegral_const_mul,cubeIntegral_laplacian_energy hu hpu,
    cubeIntegral_transport_energy_zero hu hu hpu hpu hdiv,
    cubeIntegral_pressure_energy_zero hu hp hpu hpp hdiv]
  unfold dissipation
  ring

private theorem work_bound {u f : Velocity k} {t : ℝ}
    (hu : Continuous (fun x => u (t,x))) (hf : Continuous (fun x => f (t,x))) :
    2 * cubeIntegral (fun x => ⟪u (t,x), f (t,x)⟫_ℝ) ≤
      energy u 0 t + cubeIntegral (fun x => ‖f (t,x)‖^2) := by
  unfold energy
  simp only [sub_zero]
  rw [←cubeIntegral_const_mul,←cubeIntegral_add (f := fun x => ‖u (t,x)‖^2) (g := fun x => ‖f (t,x)‖^2) (hu.norm.pow 2) (hf.norm.pow 2)]
  apply cubeIntegral_mono (continuous_const.mul (hu.inner hf)) ((hu.norm.pow 2).add (hf.norm.pow 2))
  intro x
  change 2 * ⟪u (t,x),f (t,x)⟫_ℝ ≤ ‖u (t,x)‖^2 + ‖f (t,x)‖^2
  have hh := (le_abs_self ⟪u (t,x), f (t,x)⟫_ℝ).trans (abs_real_inner_le_norm _ _)
  nlinarith [sq_nonneg (‖u (t,x)‖ - ‖f (t,x)‖)]

private theorem dissipation_continuous {u : Velocity k} {a b : ℝ} (hab : a < b)
    (hu : ContDiffOn ℝ ∞ u (slab a b)) : ContinuousOn (dissipation u) (Icc a b) := by
  have hd := (hu.fderivWithin ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ) (m := ∞) (by simp)).continuousOn
  apply continuousOn_finsetSum
  intro i _
  apply cubeIntegral_continuousOn_Icc (F := fun z : Point k => ‖spatialDerivative u z.1 z.2 (coordinateVector i)‖^2)
  apply (hd.clm_apply (continuousOn_const (c := ((0 : ℝ),coordinateVector i)))).norm.pow 2 |>.congr
  intro z hz
  change ‖spatialDerivative u z.1 z.2 (coordinateVector i)‖^2 = _
  rw [spatialDerivative_eq_within_comp hu hz.1]
  rfl

/-- A compact-cell forcing supplies uniform kinetic energy and finite total
viscous dissipation all the way to the open terminal endpoint. -/
theorem periodic_energy_estimate {ν : ℝ} (hν : 0 < ν) {u f : Velocity k} {p : Pressure k}
    (hu : ContDiffOn ℝ ∞ u (Ico (0 : ℝ) 1 ×ˢ univ))
    (hp : ContDiffOn ℝ ∞ p (Ico (0 : ℝ) 1 ×ˢ univ)) (hf : ContDiff ℝ ∞ f)
    (hpu : UnitSpatialPeriodsOn (Ico 0 1) u) (hpp : UnitSpatialPeriodsOn (Ico 0 1) p)
    (hdiv : ∀ t ∈ Ico 0 1, ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ t ∈ Ioo 0 1, ∀ x, navierStokesResidual ν u p t x = f (t,x))
    (hrest : ∀ x, u (0,x) = 0) :
    (∃ E : ℝ, 0 ≤ E ∧ ∀ t ∈ Ico 0 1, energy u 0 t ≤ E) ∧
      IntegrableOn (dissipation u) (Ioo (0 : ℝ) 1) volume := by
  let A (t : ℝ) := energy u 0 t + (2*ν)*(∫ r in (0 : ℝ)..t, dissipation u r)
  let A' (t : ℝ) := energyRate u 0 t + (2*ν)*dissipation u t
  have hfc : ContinuousOn (fun t => cubeIntegral (fun x => ‖f (t,x)‖^2)) (Icc (0 : ℝ) 1) :=
    cubeIntegral_continuousOn_Icc (F := fun z => ‖f z‖^2) (hf.norm_sq ℝ).continuous.continuousOn
  obtain ⟨C,hCpos,hC⟩ := (isCompact_Icc.image_of_continuousOn hfc).isBounded.exists_pos_norm_le
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ ∫ r in (0 : ℝ)..t, dissipation u r :=
    intervalIntegral.integral_nonneg ht (fun r _ => dissipation_nonneg u r)
  have heA (t : ℝ) (ht : 0 ≤ t) : energy u 0 t ≤ A t :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (hn t ht))
  have hl (b : ℝ) (hb : b ∈ Ioo 0 1) :
      IntervalIntegrable (dissipation u) volume 0 b ∧ A b ≤ C * Real.exp 1 := by
    have hsub : slab (dim := k) 0 b ⊆ Ico (0 : ℝ) 1 ×ˢ univ :=
      fun z hz => ⟨⟨hz.1.1,hz.1.2.trans_lt hb.2⟩,trivial⟩
    have hu' := hu.mono hsub
    have hp' := hp.mono hsub
    have hd := dissipation_continuous hb.1 hu'
    have hdi : IntervalIntegrable (dissipation u) volume 0 b := hd.intervalIntegrable_of_Icc hb.1.le
    refine ⟨hdi,?_⟩
    apply NavierStokesR3.ScalarEnergyBound.forced_gronwall_uniform (E' := A') hb.1.le hb.2.le hCpos.le
    · have hcont : ContinuousOn (fun x => ∫ r in (0 : ℝ)..x, dissipation u r) (Icc 0 b) := by
        simpa [uIcc_of_le hb.1.le] using intervalIntegral.continuousOn_primitive_interval
          (a := 0) (b := b) (μ := volume) (f := dissipation u)
          (by simpa [uIcc_of_le hb.1.le] using hd.integrableOn_Icc (μ := volume))
      exact (energy_continuousOn hu' contDiffOn_const).add (continuousOn_const.mul hcont)
    · simp [A,energy_initial_zero (v := (0 : Velocity k)) hrest]
    · intro t ht
      have ht' : t ∈ Icc 0 b := ⟨ht.1.le,ht.2.le⟩
      have hdi' : IntervalIntegrable (dissipation u) volume 0 t := (hd.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
      have hc' := hd.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hd' := intervalIntegral.integral_hasDerivAt_right hdi' (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hd.mono Ioo_subset_Icc_self) t ht) hc'
      exact (energy_hasDerivAt hu' contDiffOn_const ht).add (hd'.const_mul (2*ν))
    · intro t ht
      have ht' : t ∈ Icc 0 b := ⟨ht.1.le,ht.2.le⟩
      have ht1 : t ∈ Ico 0 1 := ⟨ht.1.le,ht.2.trans hb.2⟩
      have hfs : Continuous (fun x => f (t,x)) := hf.continuous.comp ((continuous_const (y := t)).prodMk (continuous_id : Continuous (id : DomainSpace k → DomainSpace k)))
      have bal := forced_balance (spatial_smooth hu' ht') (spatial_smooth hp' ht') hfs
        (hpu t ht1) (hpp t ht1) (hdiv t ht1) (hNS t ⟨ht.1,ht1.2⟩)
      change energyRate u 0 t + _ ≤ _
      rw [bal]
      exact (work_bound (spatial_smooth hu' ht').continuous hfs).trans (add_le_add (heA t ht.1.le)
        ((le_abs_self _).trans (hC _ ⟨t,⟨ht.1.le,ht1.2.le⟩,rfl⟩)))
    · exact ⟨hb.1.le,le_rfl⟩
  refine ⟨⟨C * Real.exp 1,by positivity,?_⟩,?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with he|hpos
    · subst t
      rw [energy_initial_zero (v := (0 : Velocity k)) hrest]
      positivity
    · exact (heA t ht.1).trans (hl t ⟨hpos,ht.2⟩).2
  · let b : Ioo (0 : ℝ) 1 → ℝ := fun t => t.1
    have hb : Tendsto b (comap b (𝓝[<] (1 : ℝ))) (𝓝 1) :=
      tendsto_comap.trans nhdsWithin_le_nhds
    have : NeBot (comap b (𝓝[<] (1 : ℝ))) := by
      apply (inferInstance : NeBot (𝓝[<] (1 : ℝ))).comap_of_range_mem
      rw [show range b = Ioo (0 : ℝ) 1 from Subtype.range_coe_subtype]
      exact Ioo_mem_nhdsLT zero_lt_one
    apply (integrableOn_Ioc_iff_integrableOn_Ioo).mp
    apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (l := comap b (𝓝[<] (1 : ℝ)))
      (b := b) (I := C * Real.exp 1 / (2 * ν)) (fun t => (hl _ t.2).1.1) hb
    apply Eventually.of_forall
    intro t
    simp only [Real.norm_of_nonneg (dissipation_nonneg u _)]
    rw [←intervalIntegral.integral_of_le t.2.1.le]
    apply (le_div_iff₀ (by positivity : 0 < 2*ν)).mpr
    have hbound := (hl _ t.2).2
    unfold A at hbound
    linarith [energy_nonneg u 0 t.1]

private theorem chartEmbedding : MeasurableEmbedding (coordinateChart 2) :=
  (coordinateChart 2).toHomeomorph.toMeasurableEquiv.measurableEmbedding

/-- The receiving Euclidean unit-cube integral and the product-coordinate
unit-cell integral use the same normalized physical volume. -/
theorem chart_preserves_unit_cell : MeasurePreserving (coordinateChart 2)
    (unitCellMeasure 2) (volume.restrict SingularClosure.unitCube) := by
  have hmp : MeasurePreserving (coordinateChart 2) volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have heq : unitCell 2 = coordinateChart 2 ⁻¹' SingularClosure.unitCube := by
    ext x
    change (0 ≤ x ∧ x ≤ 1) ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  refine ⟨hmp.measurable,?_⟩
  unfold unitCellMeasure
  rw [heq, ← chartEmbedding.restrict_map, hmp.map_eq]

structure Witness where
  velocity : Velocity 2
  pressure : Pressure 2
  force : Velocity 2

/-- Physical projections of the particular candidate obtained by periodizing
the compressed whole-space fields. The spatial operators use the source's
ordinary derivatives on the open time slab. -/
structure Source (ν : ℝ) (w : Witness) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ w.velocity (Ico (0 : ℝ) 1 ×ˢ univ)
  pressure_smooth : ContDiffOn ℝ ∞ w.pressure (Ico (0 : ℝ) 1 ×ˢ univ)
  force_smooth : ContDiff ℝ ∞ w.force
  velocity_periodic : UnitSpatialPeriodsOn (Ico 0 1) w.velocity
  pressure_periodic : UnitSpatialPeriodsOn (Ico 0 1) w.pressure
  force_periodic : UnitSpatialPeriodsOn (Ici 0) w.force
  force_time : ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ t ∉ Icc a b, ∀ x, w.force (t,x) = 0
  initial_rest : ∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| ≤ ε → ∀ x, w.velocity (t,x) = 0 ∧ w.pressure (t,x) = 0
  divergence : ∀ t ∈ Ico 0 1, ∀ x, spatialDivergence w.velocity t x = 0
  equation : ∀ t ∈ Ioo 0 1, ∀ x, navierStokesResidual ν w.velocity w.pressure t x = w.force (t,x)
  speed : ∀ M : ℝ, 0 < M → ∀ δ : ℝ, 0 < δ → ∃ t x, t ∈ Ioo (0 : ℝ) 1 ∧ 1-δ<t ∧ M<‖w.velocity (t,x)‖

abbrev U (w : Witness) : SingularClosure.Velocity := fun t x => w.velocity (t,x)
abbrev P (w : Witness) : SingularClosure.Pressure := fun t x => w.pressure (t,x)
abbrev F (w : Witness) : SingularClosure.Velocity := fun t x => w.force (t,x)

private theorem convert_pressure (w : Witness) (t : ℝ) (x : DomainSpace 2) :
    pressureGradient w.pressure t x = SingularClosure.gradient (P w t) x := by
  ext i
  change (EuclideanSpace.proj i)
    (∑ j : Fin 3, fderiv ℝ (P w t) x (SingularClosure.unitVector j) • SingularClosure.unitVector j) = _
  simp [map_sum,map_smul,SingularClosure.unitVector,SingularClosure.gradient]

private theorem front {ν : ℝ} {w : Witness} (h : Source ν w) :
    MethbokeAddon.FDSN.PreterminalNSE ν 1 (U w) (P w) (F w) := by
  refine ⟨h.velocity_smooth.mono (fun z hz => ⟨hz,trivial⟩),
    h.pressure_smooth.mono (fun z hz => ⟨hz,trivial⟩), h.velocity_periodic,h.pressure_periodic,h.divergence,?_⟩
  intro t ht x
  rcases ht.1.eq_or_lt with he|hpos
  · subst t
    obtain ⟨ε,hε,rest⟩ := h.initial_rest
    have hu : U w 0 = 0 := funext fun y => (rest 0 (by simpa using hε.le) y).1
    have hp : P w 0 = 0 := funext fun y => (rest 0 (by simpa using hε.le) y).2
    obtain ⟨a,b,ha,_,hs⟩ := h.force_time
    have hf := hs 0 (fun hz => ha.not_ge hz.1) x
    have zg : (fun r => U w r x) =ᶠ[𝓝 0] 0 := by
      filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hε) hε] with r hr
      exact (rest r (abs_le.mpr ⟨hr.1.le,hr.2.le⟩) x).1
    have ht0 : SingularClosure.timeDerivative (U w) 0 x = 0 := by
      unfold SingularClosure.timeDerivative
      rw [(zg.filter_mono nhdsWithin_le_nhds).derivWithin_eq (s := Ici (0 : ℝ)) zg.self_of_nhds]
      simp
    have hd (i : Fin 3) : SingularClosure.coordinateDerivative (0 : SingularClosure.Field) i = 0 := by
      funext y
      simp [SingularClosure.coordinateDerivative]
    change _ = _ + w.force (0,x)
    rw [ht0, hu,hp,hf]
    simp [SingularClosure.convection,SingularClosure.gradient,SingularClosure.laplacian,hd]
    rfl
  · have htD : SingularClosure.timeDerivative (U w) t x = temporalDerivative w.velocity t x := by
      unfold SingularClosure.timeDerivative temporalDerivative
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hpos)]
      rfl
    have he := h.equation t ⟨hpos,ht.2⟩ x
    unfold navierStokesResidual at he
    rw [convert_pressure] at he
    rw [htD]
    change temporalDerivative w.velocity t x + advection w.velocity t x + _ =
      ν • spatialLaplacian w.velocity t x + w.force (t,x)
    rw [←he]
    abel

theorem nativeSeed {ν : ℝ} (hν : 0 < ν) {w : Witness} (h : Source ν w) :
    MethbokeAddon.FDSN.Seed ν 1 (U w) (P w) (F w) := by
  obtain ⟨ε,hε,hr⟩ := h.initial_rest
  have h0 (x : DomainSpace 2) := (hr 0 (by simpa using hε.le) x).1
  obtain ⟨hE,hD⟩ := periodic_energy_estimate hν h.velocity_smooth h.pressure_smooth h.force_smooth
    h.velocity_periodic h.pressure_periodic h.divergence h.equation h0
  have hs (t : ℝ) (ht : t ∈ Ico 0 1) : ContDiff ℝ ∞ (U w t) :=
    h.velocity_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
  have intD (t : ℝ) (ht : t ∈ Ico 0 1) : IntegrableOn
      (MethbokeAddon.FDSN.gradientSquare (U w t)) SingularClosure.unitCube volume := by
    apply (chart_preserves_unit_cell.integrable_comp_emb chartEmbedding).mp
    apply integrable_cube
    apply continuous_finsetSum
    intro i _
    exact ((spatial_partial_contDiff (hs t ht) i).norm_sq ℝ).continuous
  have eqD (t : ℝ) (ht : t ∈ Ico 0 1) :
      MethbokeAddon.FDSN.cellDissipation (U w t) = dissipation w.velocity t := by
    unfold MethbokeAddon.FDSN.cellDissipation
    rw [← chart_preserves_unit_cell.integral_comp chartEmbedding]
    change cubeIntegral (fun x => ∑ i, ‖spatialPartial i (U w t) x‖^2) = _
    exact cubeIntegral_sum Finset.univ _ (fun i _ => ((spatial_partial_contDiff (hs t ht) i).norm_sq ℝ).continuous)
  refine ⟨hν,zero_lt_one,front h,?_,hs 0 ⟨le_rfl,zero_lt_one⟩,?_,⟨intD,?_⟩,?_⟩
  · obtain ⟨a,b,ha,hab,hf⟩ := h.force_time
    refine ⟨h.force_smooth,?_,⟨a,b,ha,hab,fun t ht => funext (hf t ht)⟩⟩
    intro t x i
    by_cases ht : 0 ≤ t
    · exact h.force_periodic t ht x i
    · have hft := hf t (fun h => ht (ha.le.trans h.1))
      change w.force (t,x+_) = w.force (t,x)
      rw [hft,hft]
  · obtain ⟨E,hE,he⟩ := hE
    refine ⟨E,hE,?_⟩
    intro t ht
    refine ⟨(chart_preserves_unit_cell.integrable_comp_emb chartEmbedding).mp
      (integrable_cube ((hs t ht).norm_sq ℝ).continuous),?_⟩
    rw [←chart_preserves_unit_cell.integral_comp chartEmbedding]
    change cubeIntegral (fun x => ‖w.velocity (t,x)‖^2) ≤ E
    simpa [energy] using he t ht
  · exact hD.congr_fun (fun t ht => (eqD t ⟨ht.1.le,ht.2⟩).symm) measurableSet_Ioo
  · intro s hs M hM
    obtain ⟨t,x,ht,ha,hl⟩ := h.speed (M+1) (by linarith) (1-s) (by linarith [hs.2])
    obtain ⟨y,hy,he⟩ := exists_cube_representative (f := U w t)
      (fun i z => h.velocity_periodic t ⟨ht.1.le,ht.2⟩ z i) x
    exact ⟨t,⟨by linarith,ht.2⟩,y,hy,by rw [he]; change M < ‖w.velocity (t,x)‖; linarith⟩

/-- The upstream periodic competitor class, with unrestricted smooth periodic
pressure, the same force and zero initial data. -/
structure GlobalSmoothCompetitor (ν : ℝ) (f : Velocity 2) where
  velocity : Velocity 2
  pressure : Pressure 2
  velocity_smooth : ContDiffOn ℝ ∞ velocity (Ici (0 : ℝ) ×ˢ univ)
  pressure_smooth : ContDiffOn ℝ ∞ pressure (Ici (0 : ℝ) ×ˢ univ)
  velocity_periodic : UnitSpatialPeriodsOn (Ici 0) velocity
  pressure_periodic : UnitSpatialPeriodsOn (Ici 0) pressure
  zero_initial_velocity : ∀ x, velocity (0,x) = 0
  divergence_free : ∀ t ∈ Ici 0, ∀ x, spatialDivergence velocity t x = 0
  navier_stokes : ∀ t ∈ Ioi 0, ∀ x, navierStokesResidual ν velocity pressure t x = f (t,x)

def receivingContext : Context Witness where
  source := Source
  seed ν w := MethbokeAddon.FDSN.Seed ν 1 (U w) (P w) (F w)
  fromRest w := ∀ x, w.velocity (0,x) = 0
  finiteEnergy w := MethbokeAddon.FDSN.BoundedCellEnergy 1 (U w)
  finiteDissipation w := MethbokeAddon.FDSN.FiniteDissipation 1 (U w)
  coreGrowth w := MethbokeAddon.FDSN.CofinalVelocityBlowup 1 (U w)
  positiveForceGap w := ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ t ∉ Icc a b, ∀ x, w.force (t,x) = 0
  globalPeriodicSmoothCompetitor ν w := Nonempty (GlobalSmoothCompetitor ν w.force)

def ProducerStatement : Prop := ∀ ν : ℝ, 0 < ν →
  ∃ w : Witness, Source ν w ∧ ¬ Nonempty (GlobalSmoothCompetitor ν w.force)

theorem nativeConclusionOfProducer (producer : ProducerStatement) : conclusion receivingContext := by
  intro ν hν
  obtain ⟨w,hw,hn⟩ := producer ν hν
  have seed := nativeSeed hν hw
  obtain ⟨ε,hε,rest⟩ := hw.initial_rest
  exact ⟨w,hw,seed,fun x => (rest 0 (by simpa using hε.le) x).1,seed.bounded_energy,
    seed.finite_dissipation,seed.terminal_blowup,hw.force_time,hn⟩

end

end AttackOnStokes.Bridges.M9_4T
