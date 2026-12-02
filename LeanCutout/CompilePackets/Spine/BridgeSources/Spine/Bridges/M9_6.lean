import Spine.Bridges.M9_5
import Spine.Bridges.M9_1
import Spine.Bridges.M9_4R
import Spine.Bridges.FDSN_PRODUCT

/-! # M9.6 · FDSN_R3_CYLINDRICAL_TRANSFER

Scope. Take the R³ seed with its finite-energy competitor class and transverse compact torus of
volume 0<V<∞. Require sufficient product-domain regularity and decay for any comparison.

Registered identity. On ℝ³×Tᵐ: E_U=VE_u, D_U=VD_u. A justified relative-energy comparison
implies absence of a global competitor in that comparison class.

Proof status in the dossier. Conditional on an additional hypothesis. Cylindrical lifting is
derived. A cylinder-wide uniqueness or cutoff argument for every smooth uniformly finite-energy
competitor remains open in this derivation. No corresponding pure Euclidean finite-energy
extension follows.

Dossier: endpoints/subspines/M9.6.md
-/

namespace AttackOnStokes.Bridges.M9_6

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (B L : Type*) where
  volumeFactor : ℝ
  lift : B → L
  energy : ℝ → B → ℝ
  dissipation : ℝ → B → ℝ
  liftEnergy : ℝ → L → ℝ
  liftDissipation : ℝ → L → ℝ
  euclideanSeed : B → Prop
  globalCompetitor : L → L → Prop
  relativeEnergyComparison : L → L → Prop

variable {B L : Type*} (ctx : Context B L)

/-- The R³ seed gives a finite-energy cylindrical solution on ℝ³×Tᵐ. Inputs:
theorem_1_1_with_dissipation, CompactLocalBlowup, unitProductMeasure_probability. -/
def step1 : Prop :=
  ∀ t b, ctx.liftEnergy t (ctx.lift b) = ctx.volumeFactor * ctx.energy t b ∧ ctx.liftDissipation t
    (ctx.lift b) = ctx.volumeFactor * ctx.dissipation t b

/-- Preterminal comparison excludes global competitors for which the relative energy test is
justified. Inputs: S1, GlobalFiniteEnergySolution, CandidateProperties.not_global_agreement,
gronwall_zero. -/
def step2 : Prop :=
  ∀ b, ctx.euclideanSeed b → ¬ ∃ v, ctx.globalCompetitor (ctx.lift b) v ∧
    ctx.relativeEnergyComparison (ctx.lift b) v

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ ∀ b, ctx.euclideanSeed b → ¬ ∃ v, ctx.globalCompetitor (ctx.lift b) v ∧
    ctx.relativeEnergyComparison (ctx.lift b) v

/-- Stronger target awaiting the additional input or construction specified in the dossier. -/
def fullTarget : Prop :=
  ∀ b, ctx.euclideanSeed b → ¬ ∃ v, ctx.globalCompetitor (ctx.lift b) v

/-- All-class exclusion follows exactly when the caller can justify comparison for every
proposed competitor of this seed. The comparison theorem remains a native input. -/
theorem fullTarget_of_comparison (restricted : step2 ctx)
    (compare : ∀ b, ctx.euclideanSeed b → ∀ v, ctx.globalCompetitor (ctx.lift b) v →
      ctx.relativeEnergyComparison (ctx.lift b) v) : fullTarget ctx := by
  intro b hb candidate
  obtain ⟨v, hv⟩ := candidate
  exact restricted b hb ⟨v, hv, compare b hb v hv⟩

end

noncomputable section
open M9_5 PeriodicClassical Set MeasureTheory Filter
open scoped ContDiff Topology InnerProductSpace

abbrev Transverse (m : ℕ) := Fin m → ℝ
abbrev Cylinder (m : ℕ) := Base × Transverse m

def chart (m : ℕ) (z : Cylinder m) : ProductSpace m :=
  productChart m ((coordinateChart 2).symm z.1,z.2)

@[simp] theorem project_chart (m : ℕ) (z : Cylinder m) : projectBase m (chart m z) = z.1 := by
  simp [chart]

theorem chart_continuous (m : ℕ) : Continuous (chart m) := by
  apply (coordinateChart (m+2)).continuous.comp
  apply continuous_pi
  intro i
  exact Fin.addCases (m := m) (n := 3)
    (fun j => by simpa [Function.comp_def] using ((continuous_apply j).comp (continuous_snd : Continuous (@Prod.snd Base (Transverse m)))))
    (fun j => by simpa [Function.comp_def] using ((continuous_apply j).comp ((coordinateChart 2).symm.continuous.comp (continuous_fst : Continuous (@Prod.fst Base (Transverse m)))))) i

/-- This derivative identity also holds for totalized derivatives at times
outside the preterminal interval. The projection has a smooth affine section
through every point, and the extension has a continuous linear left inverse. -/
theorem spatial_lift_any {m : ℕ} (u : Velocity 2) (t : ℝ) (x v : ProductSpace m) :
    spatialDerivative (liftVel m u) t x v =
      extendBase m (spatialDerivative u t (projectBase m x) (projectBase m v)) := by
  by_cases hd : DifferentiableAt ℝ (fun y : Base => u (t,y)) (projectBase m x)
  · have hh := (extendBase m).hasFDerivAt.comp x
      (hd.hasFDerivAt.comp x (projectBase m).hasFDerivAt)
    exact congrArg (fun F : ProductSpace m →L[ℝ] ProductSpace m => F v) hh.fderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun y => liftVel m u (t,y)) x := by
      intro hx
      let g (y : Base) := x + extendBase m (y-projectBase m x)
      have hg : DifferentiableAt ℝ g (projectBase m x) := by
        dsimp only [g]
        fun_prop
      have he : g (projectBase m x) = x := by simp [g]
      have h := (projectBase m).differentiableAt.comp _ ((he ▸ hx).comp _ hg)
      apply hd
      simpa [Function.comp_def,g,liftVel] using h
    simp [spatialDerivative,fderiv_zero_of_not_differentiableAt hd,
      fderiv_zero_of_not_differentiableAt hnot]

theorem grad_lift_any {m : ℕ} (u : Velocity 2) (t : ℝ) (x : ProductSpace m) :
    gradSquare (liftVel m u) t x = gradSquare u t (projectBase m x) := by
  unfold gradSquare
  rw [Fin.sum_univ_add (a := m) (b := 3)]
  simp [spatial_lift_any]

instance transverseFinite (m : ℕ) : IsFiniteMeasure (transverseMeasure m) :=
  ⟨by simp [transverseMeasure,Real.volume_Icc_pi]⟩

abbrev cellMeasure (m : ℕ) (V : ℝ) := ENNReal.ofReal V • transverseMeasure m

theorem cell_mass (m : ℕ) {V : ℝ} (hV : 0 ≤ V) : (cellMeasure m V).real univ = V := by
  simp [Measure.real,cellMeasure,transverseMeasure,Real.volume_Icc_pi,hV]

def cylinderEnergy {m : ℕ} (V : ℝ) (u : Velocity (m+2)) (t : ℝ) :=
  ∫ z : Cylinder m, ‖u (t,chart m z)‖^2 ∂(volume.prod (cellMeasure m V))

def cylinderDissipation {m : ℕ} (V : ℝ) (u : Velocity (m+2)) (t : ℝ) :=
  ∫ z : Cylinder m, gradSquare u t (chart m z) ∂(volume.prod (cellMeasure m V))

theorem kinetic_scale (m : ℕ) {V : ℝ} (hV : 0 ≤ V) (u : Velocity 2) (t : ℝ) :
    cylinderEnergy V (liftVel m u) t = V * ∫ x : Base, ‖u (t,x)‖^2 := by
  unfold cylinderEnergy
  simp only [liftVel,project_chart,norm_extend]
  simpa [cell_mass m hV] using integral_fun_fst (μ := (volume : Measure Base))
    (ν := cellMeasure m V) (fun x => ‖u (t,x)‖^2)

theorem dissipation_scale (m : ℕ) {V : ℝ} (hV : 0 ≤ V) (u : Velocity 2) (t : ℝ) :
    cylinderDissipation V (liftVel m u) t = V * ∫ x : Base, gradSquare u t x := by
  unfold cylinderDissipation
  simp only [grad_lift_any,project_chart]
  simpa [cell_mass m hV] using integral_fun_fst (μ := (volume : Measure Base))
    (ν := cellMeasure m V) (fun x => gradSquare u t x)

abbrev unitMeasure (m : ℕ) := (volume : Measure Base).prod (transverseMeasure m)

def difference {m : ℕ} (u v : Velocity (m+2)) (t : ℝ) (z : Cylinder m) :=
  v (t,chart m z) - u (t,chart m z)

def relativeEnergy {m : ℕ} (u v : Velocity (m+2)) (t : ℝ) :=
  ∫ z : Cylinder m, ‖difference u v t z‖^2 ∂unitMeasure m

def strainWork {m : ℕ} (u v : Velocity (m+2)) (t : ℝ) (z : Cylinder m) :=
  ⟪difference u v t z,spatialDerivative u t (chart m z) (difference u v t z)⟫_ℝ

def relativeDissipation {m : ℕ} (u v : Velocity (m+2)) (t : ℝ) :=
  ∫ z : Cylinder m, gradSquare (v-u) t (chart m z) ∂unitMeasure m

/-- The extra cylinder comparison assumption is the tested balance after
the pressure and transport fluxes at spatial infinity vanish. Its integrals
and its derivative are those of the physical fields. -/
structure RelativeBalance {m : ℕ} (u v : Flow (m+2)) : Prop where
  continuous : ∀ b ∈ Ioo (0 : ℝ) 1, ContinuousOn (relativeEnergy u.u v.u) (Icc 0 b)
  energy_integrable : ∀ t ∈ Ico (0 : ℝ) 1,
    Integrable (fun z => ‖difference u.u v.u t z‖^2) (unitMeasure m)
  gradient_integrable : ∀ t ∈ Ioo (0 : ℝ) 1,
    Integrable (fun z => gradSquare (v.u-u.u) t (chart m z)) (unitMeasure m)
  work_integrable : ∀ t ∈ Ioo (0 : ℝ) 1, Integrable (strainWork u.u v.u t) (unitMeasure m)
  balance : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (relativeEnergy u.u v.u)
    (-2 * u.ν * relativeDissipation u.u v.u t -
      2 * ∫ z, strainWork u.u v.u t z ∂unitMeasure m) t

def transversePeriods {m : ℕ} {E : Type*} (s : Set ℝ) (u : Point (m+2) → E) :=
  ∀ t ∈ s, ∀ x, ∀ j : Fin m, u (t,x+coordinateVector (Fin.castAdd 3 j)) = u (t,x)

structure Global {m : ℕ} (a v : Flow (m+2)) : Prop where
  viscosity : v.ν = a.ν
  force : v.f = a.f
  trace_eq : ∀ x, v.u (0,x) = a.u (0,x)
  velocity_smooth : ContDiffOn ℝ ∞ v.u (Ici (0 : ℝ) ×ˢ univ)
  pressure_smooth : ContDiffOn ℝ ∞ v.p (Ici (0 : ℝ) ×ˢ univ)
  velocity_periodic : transversePeriods (Ici 0) v.u
  pressure_periodic : transversePeriods (Ici 0) v.p
  divergence : ∀ t ∈ Ici (0 : ℝ), ∀ x, spatialDivergence v.u t x = 0
  equation : ∀ t ∈ Ioi (0 : ℝ), ∀ x, navierStokesResidual v.ν v.u v.p t x = v.f (t,x)
  finite_energy : ∃ E : ℝ, ∀ t ∈ Ici (0 : ℝ),
    Integrable (fun z => ‖v.u (t,chart m z)‖^2) (unitMeasure m) ∧ cylinderEnergy 1 v.u t ≤ E

def seed (b : Flow 2) : Prop := 0 < b.ν ∧ ∃ K : Set Base, M9_4R.sourceData b.ν ⟨b.u,b.p,b.f,K⟩

private theorem gradient_bound {b : Flow 2} {K : Set Base}
    (hc : NavierStokesR3.ProblemStatement.CandidateProperties b.ν b.u b.p b.f K)
    {s : ℝ} (hs : s ∈ Ioo 0 1) (m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 s, ∀ x,
      ‖spatialDerivative (liftVel m b.u) t x‖ ≤ B := by
  have sub : slab (dim := 2) 0 s ⊆ Ico (0 : ℝ) 1 ×ˢ univ :=
    fun z hz => ⟨⟨hz.1.1,hz.1.2.trans_lt hs.2⟩,trivial⟩
  obtain ⟨M,hM,hm⟩ := exists_gradient_bound hs.1 (hc.velocity_smooth.mono sub) hc.support_compact
  refine ⟨M*‖projectBase m‖,by positivity,?_⟩
  intro t ht x
  have hb : ‖spatialDerivative b.u t (projectBase m x)‖ ≤ M := by
    by_cases h : projectBase m x ∈ K
    · exact hm t ht _ h
    · have hn : projectBase m x ∉ tsupport (fun y : Base => b.u (t,y)) :=
        fun hx => h (hc.velocity_support t ⟨ht.1,ht.2.trans_lt hs.2⟩ hx)
      have hd := (notMem_tsupport_iff_eventuallyEq.mp hn).fderiv_eq (𝕜 := ℝ)
      simpa [spatialDerivative,hd] using hM.le
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [spatial_lift_any,norm_extend]
  calc
    _ ≤ ‖spatialDerivative b.u t (projectBase m x)‖ * ‖projectBase m w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M*(‖projectBase m‖*‖w‖) := mul_le_mul hb ((projectBase m).le_opNorm _) (norm_nonneg _) hM.le
    _ = _ := by ring

private theorem equal_on_core {m : ℕ} {u v : Velocity (m+2)} {t : ℝ}
    (hu : Continuous (fun x => u (t,x))) (hv : Continuous (fun x => v (t,x)))
    (hi : Integrable (fun z => ‖difference u v t z‖^2) (unitMeasure m))
    (hzero : relativeEnergy u v t = 0) (x : Base) :
    v (t,chart m (x,0)) = u (t,chart m (x,0)) := by
  let F (z : Cylinder m) := ‖difference u v t z‖^2
  have hf : Continuous F := (((hv.comp (chart_continuous m)).sub (hu.comp (chart_continuous m))).norm.pow 2)
  have he : F =ᵐ[unitMeasure m] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hi).mp hzero
  have hcube : Icc (0 : Transverse m) 1 ⊆ closure (interior (Icc (0 : Transverse m) 1)) := by
    have H : closure (interior (Icc (0 : Transverse m) 1)) = Icc (0 : Transverse m) 1 := by
      simp only [← pi_univ_Icc,interior_pi_set (Set.toFinite univ),interior_Icc,closure_pi_set,
        Pi.zero_apply,Pi.one_apply,closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact H.symm.subset
  have hbase : (fun y : Base => F (y,0)) =ᵐ[volume] 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod he] with y hy
    exact Measure.eqOn_of_ae_eq (f := fun z : Transverse m => F (y,z)) (g := 0) hy
      (hf.comp (continuous_const.prodMk continuous_id)).continuousOn continuousOn_const hcube (show (0 : Transverse m) ∈ Icc 0 1 by simp)
  have h := (Continuous.ae_eq_iff_eq volume (hf.comp (continuous_id.prodMk continuous_const)) continuous_const).mp hbase
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun h x)))

/-- Grönwall on the mixed domain uses only the tested relative-energy
balance. The derivative of the suspended seed is bounded by compactness of
its three-dimensional spatial support on each closed preterminal slab. -/
theorem exclusion_of_balance {m : ℕ} {b : Flow 2} (hb : seed b) :
    ¬ ∃ v, Global (suspend m b) v ∧ RelativeBalance (suspend m b) v := by
  rintro ⟨v,hv,hr⟩
  obtain ⟨hν,K,hc,rest,hi⟩ := hb
  have native := M9_4R.nativeSeed hν hc rest hi
  obtain ⟨K',hK',hg⟩ := native.terminal_blowup
  have velS : ContinuousOn (fun z : ℝ × Base => v.u (z.1,chart m (z.2,0))) (Icc (0 : ℝ) 1 ×ˢ K') := by
    apply hv.velocity_smooth.continuousOn.comp
      ((continuous_fst.prodMk ((chart_continuous m).comp (continuous_snd.prodMk continuous_const))).continuousOn)
    exact fun z hz => ⟨hz.1.1,trivial⟩
  obtain ⟨C,hC,hbound⟩ := ((isCompact_Icc.prod hK').image_of_continuousOn velS).isBounded.exists_pos_norm_le
  obtain ⟨t,ht,x,hx,hbig⟩ := hg 0 ⟨le_rfl,zero_lt_one⟩ C hC.le
  obtain ⟨B,hBpos,hB⟩ := gradient_bound hc ht m
  let a := suspend m b
  let E := relativeEnergy a.u v.u
  let D := relativeDissipation a.u v.u
  let N (r : ℝ) := ∫ z, strainWork a.u v.u r z ∂unitMeasure m
  let R (r : ℝ) := -2*b.ν*D r - 2*N r
  have hinit : E 0 = 0 := by simp [E,relativeEnergy,difference,a,hv.trace_eq]
  have hrate (r : ℝ) (hr' : r ∈ Ioo 0 t) : R r ≤ (2*B)*E r := by
    have hr1 : r ∈ Ioo 0 1 := ⟨hr'.1,hr'.2.trans ht.2⟩
    have hD : 0 ≤ D r := integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hN : -N r ≤ B*E r := by
      change -(∫ z, strainWork a.u v.u r z ∂unitMeasure m) ≤ B*(∫ z, ‖difference a.u v.u r z‖^2 ∂unitMeasure m)
      rw [←integral_neg,←integral_const_mul]
      apply integral_mono (hr.work_integrable r hr1).neg ((hr.energy_integrable r ⟨hr1.1.le,hr1.2⟩).const_mul B)
      intro z
      exact nonlinear_energy_bound _ _ (hB r ⟨hr'.1.le,hr'.2.le⟩ _)
    change -2*b.ν*D r - 2*N r ≤ _
    nlinarith [mul_nonneg hν.le hD]
  have hzero := gronwall_zero ht.1.le (hr.continuous t ht) hinit
    (fun r _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun r hr' => hr.balance r ⟨hr'.1,hr'.2.trans ht.2⟩) hrate t ⟨ht.1.le,le_rfl⟩
  have hus : Continuous (fun x => a.u (t,x)) := by
    have hbs : Continuous (fun x : Base => b.u (t,x)) :=
      (hc.velocity_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun _ => ⟨⟨ht.1.le,ht.2⟩,trivial⟩)).continuous
    exact (extendBase m).continuous.comp (hbs.comp (projectBase m).continuous)
  have hvs : Continuous (fun x => v.u (t,x)) :=
    (hv.velocity_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨ht.1.le,trivial⟩)).continuous
  have heq := equal_on_core hus hvs (hr.energy_integrable t ⟨ht.1.le,ht.2⟩) hzero x
  have hsmall := hbound _ ⟨(t,x),⟨⟨ht.1.le,ht.2.le⟩,hx⟩,rfl⟩
  change ‖v.u (t,chart m (x,0))‖ ≤ C at hsmall
  rw [heq] at hsmall
  exact hbig.not_ge (by simpa [a,suspend,liftVel] using hsmall)

def cylinderContext (m : ℕ) (V : ℝ) : Context (Flow 2) (Flow (m+2)) where
  volumeFactor := V
  lift := suspend m
  energy t b := ∫ x : Base, ‖b.u (t,x)‖^2
  dissipation t b := ∫ x : Base, gradSquare b.u t x
  liftEnergy t a := cylinderEnergy V a.u t
  liftDissipation t a := cylinderDissipation V a.u t
  euclideanSeed := seed
  globalCompetitor := Global
  relativeEnergyComparison := RelativeBalance

theorem cylindricalConclusion (m : ℕ) {V : ℝ} (hV : 0 < V) : conclusion (cylinderContext m V) :=
  ⟨fun t b => ⟨kinetic_scale m hV.le b.u t,dissipation_scale m hV.le b.u t⟩,
    fun _ hb => exclusion_of_balance hb⟩

/-- The lifted state on the noncompact base and compact transverse torus.
The compact force carrier is measured in the base directions. -/
structure CylinderSolution {m : ℕ} (V : ℝ) (a : Flow (m+2)) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ a.u (Ico (0 : ℝ) 1 ×ˢ univ)
  pressure_smooth : ContDiffOn ℝ ∞ a.p (Ico (0 : ℝ) 1 ×ˢ univ)
  force_smooth : ContDiff ℝ ∞ a.f
  velocity_periodic : transversePeriods univ a.u
  pressure_periodic : transversePeriods univ a.p
  force_periodic : transversePeriods univ a.f
  force_carrier : ∃ K : Set Base, IsCompact K ∧ ∃ c d : ℝ, 0<c ∧ c<d ∧
    ∀ t x, (t ∉ Icc c d ∨ projectBase m x ∉ K) → a.f (t,x) = 0
  trace_zero : ∀ x, a.u (0,x) = 0
  divergence : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, spatialDivergence a.u t x = 0
  momentum : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, navierStokesResidual a.ν a.u a.p t x = a.f (t,x)
  bounds : CellBounds (chart m) (volume.prod (cellMeasure m V)) a.u
  terminal : ∃ K : Set (ProductSpace m), IsCompact K ∧ ∀ s ∈ Ico (0 : ℝ) 1, ∀ M : ℝ, 0 ≤ M →
    ∃ t ∈ Ioo s 1, ∃ x ∈ K, M < ‖a.u (t,x)‖

theorem cylinder_solution {b : Flow 2} (hb : seed b) (m : ℕ) {V : ℝ} (hV : 0 < V) :
    CylinderSolution V (suspend m b) := by
  obtain ⟨hν,K,hc,rest,hi⟩ := hb
  have native := M9_4R.nativeSeed hν hc rest hi
  have : IsFiniteMeasure (cellMeasure m V) := ⟨by simp [cellMeasure,transverseMeasure,Real.volume_Icc_pi]⟩
  let G (z : Point (m+2)) : Point 2 := (z.1,projectBase m z.2)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk ((projectBase m).contDiff.comp contDiff_snd)
  have hu (t : ℝ) (ht : t ∈ Ico 0 1) : ContDiff ℝ ∞ (fun x : Base => b.u (t,x)) :=
    hc.velocity_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
  have hp (t : ℝ) (ht : t ∈ Ico 0 1) : ContDiff ℝ ∞ (fun x : Base => b.p (t,x)) :=
    hc.pressure_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
  refine ⟨(extendBase m).contDiff.comp_contDiffOn (hc.velocity_smooth.comp hG.contDiffOn
      (fun z hz => ⟨hz.1,trivial⟩)), hc.pressure_smooth.comp hG.contDiffOn (fun z hz => ⟨hz.1,trivial⟩),
    (extendBase m).contDiff.comp (hc.force_smooth.comp hG),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t _ x j
    simp [suspend,liftVel]
  · intro t _ x j
    simp [suspend,liftPres]
  · intro t _ x j
    simp [suspend,liftVel]
  · obtain ⟨c,d,hc',hcd,hoff⟩ := native.force.time_support
    refine ⟨Prod.snd '' tsupport b.f,hc.force_support.1.image continuous_snd,c,d,hc',hcd,?_⟩
    intro t x hx
    have hz : b.f (t,projectBase m x) = 0 := by
      rcases hx with ht|hsp
      · exact congrFun (hoff t ht) (projectBase m x)
      · exact image_eq_zero_of_notMem_tsupport (fun hz => hsp ⟨_,hz,rfl⟩)
    simp [suspend,liftVel,hz]
  · intro x
    change extendBase m (b.u (0,projectBase m x)) = 0
    rw [show b.u (0,projectBase m x) = 0 from hc.zero_initial_velocity _,map_zero]
  · intro t ht x
    exact (divergence_lift b.u t (hu t ht) x).trans (hc.divergence_free t ht _)
  · intro t ht x
    exact (momentum_lift (hu t ⟨ht.1.le,ht.2⟩) (hp t ⟨ht.1.le,ht.2⟩) x).trans
      (congrArg (extendBase m) (hc.navier_stokes t ht _))
  · obtain ⟨E,hE,hbound⟩ := native.bounded_energy
    refine ⟨⟨V*E,mul_nonneg hV.le hE,?_⟩,?_,?_⟩
    · intro t ht
      obtain ⟨hint,hB⟩ := hbound t ht
      refine ⟨?_,(kinetic_scale m hV.le b.u t).le.trans (mul_le_mul_of_nonneg_left hB hV.le)⟩
      simp only [suspend,liftVel,project_chart,norm_extend]
      exact hint.comp_fst _
    · intro t ht
      simp only [suspend,grad_lift_any,project_chart]
      exact (native.finite_dissipation.1 t ht).comp_fst _
    · have h := native.finite_dissipation.2.const_mul V
      exact h.congr (Eventually.of_forall (fun t => (dissipation_scale m hV.le b.u t).symm))
  · obtain ⟨L,hL,hblow⟩ := native.terminal_blowup
    refine ⟨extendBase m '' L,hL.image (extendBase m).continuous,?_⟩
    intro s hs M hM
    obtain ⟨t,ht,x,hx,hl⟩ := hblow s hs M hM
    exact ⟨t,ht,extendBase m x,⟨x,hx,rfl⟩,by simpa [suspend,liftVel] using hl⟩

end

end AttackOnStokes.Bridges.M9_6
