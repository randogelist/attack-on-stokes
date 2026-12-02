import Spine.Bridges.PeriodicClassical
import Spine.Bridges.M9_1
import Spine.Bridges.M9_4T
import Spine.Bridges.FDSN_PRODUCT

/-! # M9.5 · FDSN_PERIODIC_ALL_DIMENSIONAL_SUSPENSION

Scope. Take a matched periodic 3D seed and n≥3. Give the transverse unit torus its Haar volume V
and the product its native pressure-form operators.

Registered identity. For n≥3 the lifted Tⁿ solution with its prescribed force and zero trace has
no global smooth periodic competitor.

Proof status in the dossier. Derived on the registered inputs. The target-dimensional
compact-torus uniqueness estimate is a mathematical derivation. The copied 3D uniqueness theorem
cannot be directly instantiated at n>3.

Dossier: endpoints/subspines/M9.5.md
-/

namespace AttackOnStokes.Bridges.M9_5

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (B L : Type*) where
  seed : B → Prop
  lift : ℕ → B → L
  preterminal : ℕ → L → Prop
  fromRest : ℕ → L → Prop
  competitor : ℕ → L → L → Prop
  agreesOn : ℝ → L → L → Prop

variable {B L : Type*} (ctx : Context B L)

/-- A three-dimensional periodic seed lifts to a preterminal Tⁿ solution for each n≥3. Inputs:
periodic_corollary, Seed, unitProductMeasure_probability. -/
def step1 : Prop :=
  ∀ n, 3 ≤ n → ∀ b, ctx.seed b → ctx.preterminal n (ctx.lift n b) ∧ ctx.fromRest n (ctx.lift n b)

/-- Classical uniqueness on the target torus follows on every slab [0,b], b<1. Inputs: S1,
classical_uniqueness_on_Icc, gronwall_zero. -/
def step2 : Prop :=
  ∀ n, 3 ≤ n → ∀ b v, ctx.seed b → ctx.competitor n (ctx.lift n b) v → ∀ t ∈ Set.Ico (0 : ℝ) 1,
    ctx.agreesOn t v (ctx.lift n b)

/-- There is no global smooth periodic competitor for this lifted force and initial trace. Inputs:
S2. -/
def step3 : Prop :=
  ∀ n, 3 ≤ n → ∀ b, ctx.seed b → ¬ ∃ v, ctx.competitor n (ctx.lift n b) v

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

noncomputable section
open PeriodicClassical Set MeasureTheory
open scoped ContDiff

abbrev Base := DomainSpace 2
abbrev ProductSpace (m : ℕ) := DomainSpace (m+2)

def projectBase (m : ℕ) : ProductSpace m →L[ℝ] Base :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Fin.natAdd m i))

def extendBase (m : ℕ) : Base →L[ℝ] ProductSpace m :=
  (EuclideanSpace.equiv (Fin (m+3)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin (m+3) =>
      Fin.addCases (fun _ => 0) (fun j => (EuclideanSpace.proj j : Base →L[ℝ] ℝ)) i))

@[simp] theorem project_extend (m : ℕ) (x : Base) : projectBase m (extendBase m x) = x := by
  ext i
  simp [projectBase, extendBase]

@[simp] theorem project_axis_old (m : ℕ) (i : Fin 3) :
    projectBase m (coordinateVector (Fin.natAdd m i)) = coordinateVector i := by
  ext j
  simp [projectBase, coordinateVector]

@[simp] theorem project_axis_new (m : ℕ) (k : Fin m) :
    projectBase m (coordinateVector (Fin.castAdd 3 k)) = 0 := by
  ext j
  simp [projectBase, coordinateVector]
  intro h
  have hh := congrArg Fin.val h
  simp at hh
  omega

@[simp] theorem extend_axis (m : ℕ) (i : Fin 3) :
    extendBase m (coordinateVector i) = @coordinateVector (m+2) (Fin.natAdd m i) := by
  ext j
  refine Fin.addCases (m := m) (n := 3) ?_ ?_ j
  · intro l
    simp [extendBase, coordinateVector]
    intro h
    have hh := congrArg Fin.val h
    simp at hh
    omega
  · intro l
    simp [extendBase, coordinateVector]

def liftVel (m : ℕ) (u : Velocity 2) : Velocity (m+2) :=
  fun z => extendBase m (u (z.1, projectBase m z.2))

def liftPres (m : ℕ) (p : Pressure 2) : Pressure (m+2) :=
  fun z => p (z.1, projectBase m z.2)

private theorem spatialLift {m : ℕ} (u : Velocity 2) (t : ℝ) (x : ProductSpace m)
    (hu : ContDiff ℝ ∞ (fun y : Base => u (t,y))) (v : ProductSpace m) :
    spatialDerivative (liftVel m u) t x v =
      extendBase m (spatialDerivative u t (projectBase m x) (projectBase m v)) := by
  have hh := (extendBase m).hasFDerivAt.comp x
    (((hu.differentiable (by norm_num) _).hasFDerivAt).comp x (projectBase m).hasFDerivAt)
  exact congrArg (fun F : ProductSpace m →L[ℝ] ProductSpace m => F v) hh.fderiv

theorem divergence_lift {m : ℕ} (u : Velocity 2) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun y : Base => u (t,y))) (x : ProductSpace m) :
    spatialDivergence (liftVel m u) t x = spatialDivergence u t (projectBase m x) := by
  unfold spatialDivergence
  rw [Fin.sum_univ_add (a := m) (b := 3)]
  simp [spatialLift, hu, extendBase]

private theorem space_chain {m : ℕ} (f : Base → Base) (hf : ContDiff ℝ ∞ f)
    (x v : ProductSpace m) :
    fderiv ℝ (fun y => extendBase m (f (projectBase m y))) x v =
      extendBase m (fderiv ℝ f (projectBase m x) (projectBase m v)) := by
  have hh := (extendBase m).hasFDerivAt.comp x
    (((hf.differentiable (by norm_num) _).hasFDerivAt).comp x (projectBase m).hasFDerivAt)
  exact congrArg (fun F : ProductSpace m →L[ℝ] ProductSpace m => F v) hh.fderiv

theorem laplacian_lift {m : ℕ} (u : Velocity 2) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun y : Base => u (t,y))) (x : ProductSpace m) :
    spatialLaplacian (liftVel m u) t x = extendBase m (spatialLaplacian u t (projectBase m x)) := by
  unfold spatialLaplacian
  rw [Fin.sum_univ_add (a := m) (b := 3), map_sum]
  have hz : fderiv ℝ (fun _ : ProductSpace m => (0 : ProductSpace m)) x = 0 :=
    (hasFDerivAt_const (0 : ProductSpace m) x).fderiv
  simp only [spatialLift, hu, project_axis_old, project_axis_new, map_zero,
    hz, zero_apply, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  exact (space_chain (fun y => spatialDerivative u t y (coordinateVector i))
    (spatial_partial_contDiff hu i) x (@coordinateVector (m+2) (Fin.natAdd m i))).trans
      (by rw [project_axis_old])

theorem pressure_lift {m : ℕ} (p : Pressure 2) (t : ℝ)
    (hp : ContDiff ℝ ∞ (fun y : Base => p (t,y))) (x : ProductSpace m) :
    pressureGradient (liftPres m p) t x = extendBase m (pressureGradient p t (projectBase m x)) := by
  have hh := ((hp.differentiable (by norm_num) (projectBase m x)).hasFDerivAt).comp x
    (projectBase m).hasFDerivAt
  unfold pressureGradient
  rw [Fin.sum_univ_add (a := m) (b := 3), map_sum]
  have hid : fderiv ℝ (fun y => liftPres m p (t,y)) x =
      (fderiv ℝ (fun y => p (t,y)) (projectBase m x)).comp (projectBase m) := hh.fderiv
  simp [hid]

theorem momentum_lift {m : ℕ} {u : Velocity 2} {p : Pressure 2} {ν t : ℝ}
    (hu : ContDiff ℝ ∞ (fun y : Base => u (t,y))) (hp : ContDiff ℝ ∞ (fun y : Base => p (t,y)))
    (x : ProductSpace m) :
    navierStokesResidual ν (liftVel m u) (liftPres m p) t x =
      extendBase m (navierStokesResidual ν u p t (projectBase m x)) := by
  have htime : temporalDerivative (liftVel m u) t x =
      extendBase m (temporalDerivative u t (projectBase m x)) := by
    by_cases ht : DifferentiableAt ℝ (fun s : ℝ => u (s,projectBase m x)) t
    · have hh := (extendBase m).hasFDerivAt.comp t ht.hasFDerivAt
      exact congrArg (fun F : ℝ →L[ℝ] ProductSpace m => F 1) hh.fderiv
    · have hnot : ¬ DifferentiableAt ℝ (fun s : ℝ => liftVel m u (s,x)) t := by
        intro hd
        have h := (projectBase m).differentiableAt.comp t hd
        apply ht
        simpa [Function.comp_def, liftVel] using h
      simp [temporalDerivative, fderiv_zero_of_not_differentiableAt ht,
        fderiv_zero_of_not_differentiableAt hnot]
  unfold navierStokesResidual advection
  rw [htime, laplacian_lift u t hu, pressure_lift p t hp, spatialLift u t x hu]
  simp [liftVel]

@[simp] theorem norm_extend (m : ℕ) (x : Base) : ‖extendBase m x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_add (a := m) (b := 3)]
  simp [extendBase]

private def projectPoint (m : ℕ) (z : Point (m+2)) : Point 2 := (z.1, projectBase m z.2)

private theorem projectPoint_smooth (m : ℕ) : ContDiff ℝ ∞ (projectPoint m) :=
  contDiff_fst.prodMk ((projectBase m).contDiff.comp contDiff_snd)

private theorem lift_smoothOn {m : ℕ} {S : Set ℝ} {u : Velocity 2}
    (hu : ContDiffOn ℝ ∞ u (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (liftVel m u) (S ×ˢ univ) :=
  (extendBase m).contDiff.comp_contDiffOn
    (hu.comp (projectPoint_smooth m).contDiffOn (fun _ hz => ⟨hz.1, trivial⟩))

private theorem lift_pressure_smoothOn {m : ℕ} {S : Set ℝ} {p : Pressure 2}
    (hp : ContDiffOn ℝ ∞ p (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (liftPres m p) (S ×ˢ univ) :=
  hp.comp (projectPoint_smooth m).contDiffOn (fun _ hz => ⟨hz.1,trivial⟩)

private theorem project_periods {m : ℕ} {S : Set ℝ} {V : Type*} {g : Point 2 → V}
    (hp : UnitSpatialPeriodsOn S g) :
    UnitSpatialPeriodsOn S (g ∘ projectPoint m) := by
  intro t ht x i
  refine Fin.addCases (m := m) (n := 3) ?_ ?_ i
  · intro j
    simp [projectPoint]
  · intro j
    simpa [projectPoint] using hp t ht (projectBase m x) j

private theorem lift_periods {m : ℕ} {S : Set ℝ} {u : Velocity 2}
    (hu : UnitSpatialPeriodsOn S u) : UnitSpatialPeriodsOn S (liftVel m u) :=
  fun t ht x i => congrArg (extendBase m) (project_periods hu t ht x i)

/-- A pressure-form field, with the force and viscosity fixed as part of the datum. -/
structure Flow (k : ℕ) where
  ν : ℝ
  u : Velocity k
  p : Pressure k
  f : Velocity k

def suspend (m : ℕ) (b : Flow 2) : Flow (m+2) :=
  ⟨b.ν, liftVel m b.u, liftPres m b.p, liftVel m b.f⟩

/-- Smoothness is relative at the endpoints. Divergence and the equation use
the actual flat differential operators. -/
structure SolvesOn {k : ℕ} (a : Flow k) (S : Set ℝ) (P : Set ℝ) : Prop where
  smooth_u : ContDiffOn ℝ ∞ a.u (S ×ˢ univ)
  smooth_p : ContDiffOn ℝ ∞ a.p (S ×ˢ univ)
  periods_u : UnitSpatialPeriodsOn S a.u
  periods_p : UnitSpatialPeriodsOn S a.p
  div_free : ∀ t ∈ S, ∀ x, spatialDivergence a.u t x = 0
  momentum : ∀ t ∈ P, ∀ x, navierStokesResidual a.ν a.u a.p t x = a.f (t,x)

private theorem spatialOn {k : ℕ} {S : Set ℝ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : Point k → V} (h : ContDiffOn ℝ ∞ g (S ×ˢ univ))
    {t : ℝ} (ht : t ∈ S) : ContDiff ℝ ∞ (fun x => g (t,x)) :=
  contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨ht,trivial⟩))

theorem SolvesOn.suspend {m : ℕ} {a : Flow 2} {S P : Set ℝ}
    (h : SolvesOn a S P) (hPS : P ⊆ S) : SolvesOn (M9_5.suspend m a) S P := by
  refine ⟨lift_smoothOn h.smooth_u, lift_pressure_smoothOn h.smooth_p, lift_periods h.periods_u,
    project_periods h.periods_p, ?_, ?_⟩
  · intro t ht x
    exact (divergence_lift a.u t (spatialOn h.smooth_u ht) x).trans (h.div_free t ht _)
  · intro t ht x
    exact (momentum_lift (spatialOn h.smooth_u (hPS ht)) (spatialOn h.smooth_p (hPS ht)) x).trans
      (congrArg (extendBase m) (h.momentum t ht _))

structure ForceAdmissible {k : ℕ} (f : Velocity k) : Prop where
  smooth : ContDiff ℝ ∞ f
  periods : UnitSpatialPeriodsOn univ f
  support_time : ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ t ∉ Icc a b, ∀ x, f (t,x) = 0

theorem ForceAdmissible.suspend {m : ℕ} {f : Velocity 2} (h : ForceAdmissible f) :
    ForceAdmissible (liftVel m f) := by
  refine ⟨(extendBase m).contDiff.comp (h.smooth.comp (projectPoint_smooth m)),
    lift_periods h.periods, ?_⟩
  obtain ⟨a,b,ha,hab,hs⟩ := h.support_time
  exact ⟨a,b,ha,hab, fun t ht x => by simp [liftVel, hs t ht]⟩

def FromRest {k : ℕ} (u : Velocity k) := ∀ x, u (0,x) = 0

def CofinalSpeed {k : ℕ} (u : Velocity k) :=
  ∀ s ∈ Ico (0 : ℝ) 1, ∀ M : ℝ, 0 ≤ M → ∃ t ∈ Ioo s 1, ∃ x : DomainSpace k,
    (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ M < ‖u (t,x)‖

theorem CofinalSpeed.suspend {m : ℕ} {u : Velocity 2} (h : CofinalSpeed u) :
    CofinalSpeed (liftVel m u) := by
  intro s hs M hM
  obtain ⟨t,ht,x,hx,hl⟩ := h s hs M hM
  refine ⟨t,ht,extendBase m x,?_,by simpa [liftVel] using hl⟩
  intro i
  refine Fin.addCases (m := m) (n := 3) ?_ ?_ i
  · intro j
    simp [extendBase]
  · intro j
    simpa [extendBase] using hx j

/-- The comparison permits each solution its own smooth periodic pressure. -/
structure GlobalCompetitor {k : ℕ} (u v : Flow k) : Prop where
  same_viscosity : v.ν = u.ν
  same_force : v.f = u.f
  same_trace : ∀ x, v.u (0,x) = u.u (0,x)
  solves : SolvesOn v (Ici 0) (Ioi 0)

theorem agree_before_one {k : ℕ} {u v : Flow k} (hν : 0 ≤ u.ν)
    (hu : SolvesOn u (Ico 0 1) (Ioo 0 1)) (hv : GlobalCompetitor u v)
    {t : ℝ} (ht : t ∈ Ico 0 1) : ∀ x, v.u (t,x) = u.u (t,x) := by
  have hs : Icc (0 : ℝ) t ⊆ Ico 0 1 := fun r hr => ⟨hr.1,hr.2.trans_lt ht.2⟩
  have hg : Icc (0 : ℝ) t ⊆ Ici 0 := fun _ hr => hr.1
  have hk : Ioo (0 : ℝ) t ⊆ Ioo 0 1 := fun r hr => ⟨hr.1,hr.2.trans ht.2⟩
  apply classical_uniqueness_on_Icc (f := u.f) hν
    (hv.solves.smooth_u.mono (prod_mono_left hg)) (hu.smooth_u.mono (prod_mono_left hs))
    (hv.solves.smooth_p.mono (prod_mono_left hg)) (hu.smooth_p.mono (prod_mono_left hs))
    (fun r hr => hv.solves.periods_u r (hg hr)) (fun r hr => hu.periods_u r (hs hr))
    (fun r hr => hv.solves.periods_p r (hg hr)) (fun r hr => hu.periods_p r (hs hr))
    (fun r hr => hv.solves.div_free r hr.1.le)
    (fun r hr => hu.div_free r ⟨hr.1.le,(hk hr).2⟩)
    (fun r hr x => by simpa only [←hv.same_viscosity, ←hv.same_force] using hv.solves.momentum r hr.1 x)
    (fun r hr => hu.momentum r (hk hr)) hv.same_trace t ⟨ht.1,le_rfl⟩

theorem no_global_periodic_competitor {k : ℕ} {u : Flow k} (hν : 0 ≤ u.ν)
    (hu : SolvesOn u (Ico 0 1) (Ioo 0 1)) (hc : CofinalSpeed u.u) :
    ¬ ∃ v, GlobalCompetitor u v := by
  rintro ⟨v,hv⟩
  let K := (coordinateChart k) '' unitCell k
  have hK : IsCompact K := (show IsCompact (unitCell k) from isCompact_Icc).image
    (coordinateChart k).continuous
  have hs : ContinuousOn v.u (Icc (0 : ℝ) 1 ×ˢ K) :=
    hv.solves.smooth_u.continuousOn.mono (fun _ hz => ⟨hz.1.1,trivial⟩)
  obtain ⟨M,hM,hm⟩ := ((isCompact_Icc.prod hK).image_of_continuousOn hs).isBounded.exists_pos_norm_le
  obtain ⟨t,ht,x,hx,hl⟩ := hc 0 ⟨le_rfl,zero_lt_one⟩ M hM.le
  have hxK : x ∈ K := ⟨(coordinateChart k).symm x, ⟨fun i => (hx i).1,fun i => (hx i).2⟩,
    (coordinateChart k).apply_symm_apply x⟩
  have hbound := hm _ ⟨(t,x),⟨⟨ht.1.le,ht.2.le⟩,hxK⟩,rfl⟩
  rw [agree_before_one hν hu hv ⟨ht.1.le,ht.2⟩ x] at hbound
  exact hl.not_ge hbound

/-- The order on the product cell is the three base coordinates first in
the integration pair. In the flat coordinate vector the base occupies the
last three entries and all transverse coordinates occupy the first entries. -/
def productChart (m : ℕ) (xy : Coordinates 2 × (Fin m → ℝ)) : ProductSpace m :=
  coordinateChart (m+2) (Fin.addCases (m := m) (n := 3) xy.2 xy.1)

@[simp] theorem project_productChart (m : ℕ) (xy : Coordinates 2 × (Fin m → ℝ)) :
    projectBase m (productChart m xy) = coordinateChart 2 xy.1 := by
  ext j
  simp [productChart, projectBase, coordinateChart]

def gradSquare {k : ℕ} (u : Velocity k) (t : ℝ) (x : DomainSpace k) : ℝ :=
  ∑ i, ‖spatialDerivative u t x (coordinateVector i)‖ ^ 2

theorem gradSquare_lift {m : ℕ} (u : Velocity 2) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x : Base => u (t,x))) (x : ProductSpace m) :
    gradSquare (liftVel m u) t x = gradSquare u t (projectBase m x) := by
  unfold gradSquare
  rw [Fin.sum_univ_add (a := m) (b := 3)]
  simp [spatialLift,hu]

structure CellBounds {k : ℕ} {A : Type*} [MeasurableSpace A] (c : A → DomainSpace k)
    (μ : Measure A) (u : Velocity k) : Prop where
  kinetic : ∃ E : ℝ, 0 ≤ E ∧ ∀ t ∈ Ico (0 : ℝ) 1,
    Integrable (fun y => ‖u (t,c y)‖ ^ 2) μ ∧ (∫ y, ‖u (t,c y)‖ ^ 2 ∂μ) ≤ E
  spatial : ∀ t ∈ Ico (0 : ℝ) 1, Integrable (fun y => gradSquare u t (c y)) μ
  dissipation : IntegrableOn (fun t => ∫ y, gradSquare u t (c y) ∂μ) (Ioo (0 : ℝ) 1) volume

abbrev transverseMeasure (m : ℕ) := volume.restrict (Icc (0 : Fin m → ℝ) 1)

abbrev baseMeasure := volume.restrict (Icc (0 : Coordinates 2) 1)

theorem CellBounds.suspend {m : ℕ} {u : Velocity 2}
    (hu : ContDiffOn ℝ ∞ u (Ico (0 : ℝ) 1 ×ˢ univ))
    (bounds : CellBounds (coordinateChart 2) baseMeasure u) :
    CellBounds (productChart m) (baseMeasure.prod (transverseMeasure m)) (liftVel m u) := by
  have : IsFiniteMeasure (transverseMeasure m) :=
    ⟨by simp [transverseMeasure, Real.volume_Icc_pi]⟩
  have hmass : (transverseMeasure m).real univ = 1 := FDSN_PRODUCT.unitCell_mass m
  have havg (f : Coordinates 2 → ℝ) :
      ∫ xy, f xy.1 ∂baseMeasure.prod (transverseMeasure m) = ∫ y, f y ∂baseMeasure :=
    by simpa [hmass] using (integral_fun_fst (μ := baseMeasure) (ν := transverseMeasure m) f)
  have hgrad (t : ℝ) (ht : t ∈ Ico 0 1) (xy : Coordinates 2 × (Fin m → ℝ)) :
      gradSquare (liftVel m u) t (productChart m xy) =
        gradSquare u t (coordinateChart 2 xy.1) := by
    simp [gradSquare_lift u t (spatialOn hu ht)]
  obtain ⟨E,hE,he⟩ := bounds.kinetic
  refine ⟨⟨E,hE,?_⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨hint,hbound⟩ := he t ht
    simp only [liftVel, project_productChart, norm_extend]
    exact ⟨hint.comp_fst _, by rw [havg (fun y => ‖u (t,coordinateChart 2 y)‖ ^ 2)]; exact hbound⟩
  · intro t ht
    simp only [hgrad t ht]
    exact (bounds.spatial t ht).comp_fst _
  · apply bounds.dissipation.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    simp only [hgrad t ⟨ht.1.le,ht.2⟩]
    exact (havg (fun y => gradSquare u t (coordinateChart 2 y))).symm

/-- The receiving three-dimensional periodic seed at the unit horizon. -/
structure MatchedSeed (b : Flow 2) : Prop where
  positive_viscosity : 0 < b.ν
  preterminal : SolvesOn b (Ico 0 1) (Ico 0 1)
  force : ForceAdmissible b.f
  from_rest : FromRest b.u
  cell : CellBounds (coordinateChart 2) baseMeasure b.u
  cofinal : CofinalSpeed b.u

/-- All target equations, function-space bounds, and blow-up witnesses on the
target-dimensional unit torus, in its base/transverse integration chart. -/
structure SuspendedSeed {m : ℕ} (a : Flow (m+2)) : Prop where
  positive_viscosity : 0 < a.ν
  preterminal : SolvesOn a (Ico 0 1) (Ico 0 1)
  force : ForceAdmissible a.f
  cell : CellBounds (productChart m) (baseMeasure.prod (transverseMeasure m)) a.u
  cofinal : CofinalSpeed a.u

theorem suspended_seed {m : ℕ} {b : Flow 2} (hb : MatchedSeed b) :
    SuspendedSeed (suspend m b) :=
  ⟨hb.positive_viscosity,hb.preterminal.suspend Subset.rfl,hb.force.suspend,
    hb.cell.suspend hb.preterminal.smooth_u,hb.cofinal.suspend⟩

private theorem SolvesOn.interior {k : ℕ} {b : Flow k} (h : SolvesOn b (Ico 0 1) (Ico 0 1)) :
    SolvesOn b (Ico 0 1) (Ioo 0 1) :=
  {h with momentum := fun t ht => h.momentum t ⟨ht.1.le,ht.2⟩}

abbrev TargetFlow := Σ m, Flow (m+2)

def periodicContext : Context (Flow 2) TargetFlow where
  seed := MatchedSeed
  lift n b := ⟨n-3,suspend (n-3) b⟩
  preterminal n a := a.1 + 3 = n ∧ SuspendedSeed a.2
  fromRest _ a := FromRest a.2.u
  competitor n a v := a.1 + 3 = n ∧ ∃ w : Flow (a.1+2), v = ⟨a.1,w⟩ ∧ GlobalCompetitor a.2 w
  agreesOn t v a := ∃ w : Flow (a.1+2), v = ⟨a.1,w⟩ ∧ ∀ x, w.u (t,x) = a.2.u (t,x)

/-- A matched periodic seed in dimension three suspends to every dimension
at least three. Every global smooth periodic competitor with the same force,
viscosity, and trace is excluded by target-dimensional classical uniqueness. -/
theorem periodicSuspensionConclusion : conclusion periodicContext := by
  refine ⟨?_,?_,?_⟩
  · intro n hn b hb
    refine ⟨⟨Nat.sub_add_cancel hn,suspended_seed hb⟩,?_⟩
    intro x
    change extendBase (n-3) (b.u (0,projectBase (n-3) x)) = 0
    rw [hb.from_rest, map_zero]
  · intro n _ b v hb hv t ht
    obtain ⟨_,w,rfl,hw⟩ := hv
    have seed := suspended_seed (m := n-3) hb
    exact ⟨w,rfl,agree_before_one seed.positive_viscosity.le seed.preterminal.interior hw ht⟩
  · intro n _ b hb
    rintro ⟨v,_,w,_,hw⟩
    have seed := suspended_seed (m := n-3) hb
    exact no_global_periodic_competitor seed.positive_viscosity.le seed.preterminal.interior
      seed.cofinal ⟨w,hw⟩

end

end AttackOnStokes.Bridges.M9_5
