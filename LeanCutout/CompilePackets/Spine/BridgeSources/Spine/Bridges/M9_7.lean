import Spine.Bridges.M9_5
import Spine.Bridges.CompactPrefix
import Mathlib.Tactic.Module
import Spine.Bridges.M9_1
import Spine.Bridges.M9_4

/-! # M9.7 · FDSN_PREFIX_SINGULAR_FAMILIES

Scope. Fix an admitted seed and a preterminal restart 0<s<T*. Let h be a nonzero smooth
solenoidal field supported in a compact subinterval of (0,s), with spatial localization or decay
as the domain requires.

Registered identity. uλ=u+λh, fλ=f+λ(hₜ−νΔh+B(u,h)+B(h,u))+λ²B(h,h), with (uλ,fλ)=(u,f) on the
tail; compact nonzero smooth h gives fλ≠fμ for λ≠μ.

Proof status in the dossier. Derived on the registered inputs. This family requires a supplied
compatible seed. The source phase families are special cases of compensated-force constructions,
with their own supports and parameters; they do not prove this arbitrary-prefix or
all-dimensional theorem. Broader competitor exclusion requires a justified uniqueness argument.

Dossier: endpoints/subspines/M9.7.md
-/

namespace AttackOnStokes.Bridges.M9_7

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X : Type*) where
  base : X
  correction : X
  baseForce : X
  linearTerm : X
  quadraticTerm : X
  velocity : ℝ → X
  force : ℝ → X
  tail : X → X
  trace : X → X
  admissible : X → Prop
  finiteEnergy : X → Prop
  compactNonzero : X → Prop

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (ctx : Context X)

/-- An arbitrary real parameter changes the prefix while preserving the tail and initial state.
Inputs: residualForce, tsupport_residualForce_sub_subset, cofinalVelocityBlowup_of_late_eq. -/
def step1 : Prop :=
  ∀ r, ctx.velocity r = ctx.base + r • ctx.correction ∧ ctx.force r = ctx.baseForce + r •
    ctx.linearTerm + r ^ 2 • ctx.quadraticTerm ∧ ctx.tail (ctx.velocity r) = ctx.tail ctx.base ∧
    ctx.tail (ctx.force r) = ctx.tail ctx.baseForce ∧ ctx.trace (ctx.velocity r) = ctx.trace
    ctx.base

/-- The family is injective by velocity and admits distinct forces for compact smooth prefixes.
Inputs: S1, residualForce, gronwall_zero, localizedPairForce_projectedSeparation. -/
def step2 : Prop :=
  ctx.compactNonzero ctx.correction → Function.Injective ctx.velocity ∧ Function.Injective ctx.force

/-- The receiving admissibility and finite energy persist for each parameter. Inputs: S1,
admissiblePeriodicForce_residual, localizedPair_exactRealization, FDSN_R3. -/
def step3 : Prop :=
  ∀ r, ctx.admissible (ctx.force r) ∧ ctx.finiteEnergy (ctx.velocity r)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

noncomputable section
open PeriodicClassical Set MeasureTheory Filter CompactPrefix
open scoped ContDiff Topology InnerProductSpace
variable {k : ℕ} {T : ℝ}

/-- Kinetic and viscous bounds in a physical integration chart up to the
given horizon. On Euclidean space use the identity chart and Lebesgue volume. -/
structure BoundsOn (T : ℝ) {k : ℕ} {A : Type*} [MeasurableSpace A] (c : A → DomainSpace k)
    (μ : Measure A) (u : Velocity k) : Prop where
  kinetic : ∃ E : ℝ, 0 ≤ E ∧ ∀ t ∈ Ico (0 : ℝ) T,
    Integrable (fun y => ‖u (t,c y)‖ ^ 2) μ ∧ (∫ y, ‖u (t,c y)‖ ^ 2 ∂μ) ≤ E
  spatial : ∀ t ∈ Ico (0 : ℝ) T, Integrable (fun y => M9_5.gradSquare u t (c y)) μ
  dissipation : IntegrableOn (fun t => ∫ y, M9_5.gradSquare u t (c y) ∂μ) (Ioo (0 : ℝ) T) volume


def vel (u h : Velocity k) (r : ℝ) : Velocity k := u + r • h

def linearForce (ν : ℝ) (u h : Velocity k) (z : Point k) : DomainSpace k :=
  temporalDerivative h z.1 z.2 - ν • spatialLaplacian h z.1 z.2 +
    spatialDerivative h z.1 z.2 (u z) + spatialDerivative u z.1 z.2 (h z)

def quadForce (h : Velocity k) (z : Point k) : DomainSpace k := advection h z.1 z.2

def compensated (ν : ℝ) (u h f : Velocity k) (r : ℝ) : Velocity k :=
  f + r • linearForce ν u h + (r^2) • quadForce h

private theorem Dvel {u h : Velocity k} (r : ℝ) {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x))) (hh : ContDiff ℝ ∞ (fun x => h (t,x))) (x : DomainSpace k) :
    spatialDerivative (vel u h r) t x = spatialDerivative u t x + r • spatialDerivative h t x := by
  unfold spatialDerivative
  change fderiv ℝ (fun y => u (t,y) + r • h (t,y)) x = _
  exact ((hu.differentiable (by simp) x).hasFDerivAt.add
    ((hh.differentiable (by simp) x).hasFDerivAt.const_smul r)).fderiv

private theorem lap_vel {u h : Velocity k} (r : ℝ) {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x))) (hh : ContDiff ℝ ∞ (fun x => h (t,x))) (x : DomainSpace k) :
    spatialLaplacian (vel u h r) t x = spatialLaplacian u t x + r • spatialLaplacian h t x := by
  unfold spatialLaplacian
  simp only [Dvel r hu hh, _root_.add_apply, _root_.smul_apply, Finset.smul_sum,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hud := (spatial_partial_contDiff hu i).differentiable (by simp) x
  have hhd := (spatial_partial_contDiff hh i).differentiable (by simp) x
  exact congrArg (fun A : DomainSpace k →L[ℝ] DomainSpace k => A (coordinateVector i))
    (hud.hasFDerivAt.add (hhd.hasFDerivAt.const_smul r)).fderiv

theorem residual_polynomial {u h : Velocity k} (p : Pressure k) (ν r t : ℝ) (x : DomainSpace k)
    (hu : ContDiff ℝ ∞ (fun y => u (t,y))) (hh : ContDiff ℝ ∞ (fun y => h (t,y)))
    (htu : DifferentiableAt ℝ (fun s : ℝ => u (s,x)) t)
    (hth : DifferentiableAt ℝ (fun s : ℝ => h (s,x)) t) :
    navierStokesResidual ν (vel u h r) p t x =
      navierStokesResidual ν u p t x + r • linearForce ν u h (t,x) + r^2 • quadForce h (t,x) := by
  have htime : temporalDerivative (vel u h r) t x =
      temporalDerivative u t x + r • temporalDerivative h t x := by
    unfold temporalDerivative
    change fderiv ℝ (fun s => u (s,x) + r • h (s,x)) t 1 = _
    exact congrArg (fun A : ℝ →L[ℝ] DomainSpace k => A 1)
      (htu.hasFDerivAt.add (hth.hasFDerivAt.const_smul r)).fderiv
  unfold navierStokesResidual linearForce quadForce advection
  rw [htime, lap_vel r hu hh, Dvel r hu hh]
  simp only [vel, Pi.add_apply, Pi.smul_apply, _root_.add_apply, map_add, map_smul, smul_apply]
  module

/-- The compact positive-time interval is strictly before the restart. -/
structure Prefix (s : ℝ) (h : Velocity k) : Prop where
  smooth : ContDiff ℝ ∞ h
  solenoidal : ∀ t x, spatialDivergence h t x = 0
  localization : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < s ∧
    ∀ t ∉ Icc a b, ∀ x, h (t,x) = 0

private theorem from_germ {u h : Velocity k} (ν r t : ℝ) (x : DomainSpace k)
    (hg : ∀ᶠ t' in 𝓝 t, ∀ y, h (t',y) = 0) :
    linearForce ν u h (t,x) = 0 ∧ quadForce h (t,x) = 0 ∧
    ∀ p : Pressure k, navierStokesResidual ν (vel u h r) p t x = navierStokesResidual ν u p t x := by
  have hh : (fun y => h (t,y)) = 0 := funext hg.self_of_nhds
  have hvs : (fun y => vel u h r (t,y)) = (fun y => u (t,y)) :=
    funext fun y => by simp [vel,hg.self_of_nhds y]
  have hD (y : DomainSpace k) : spatialDerivative h t y = 0 := by
    simp [spatialDerivative,hh]
  have hDv (y : DomainSpace k) : spatialDerivative (vel u h r) t y = spatialDerivative u t y := by
    simp [spatialDerivative,hvs]
  have hL : spatialLaplacian h t x = 0 := by simp [spatialLaplacian,hD]
  have hLv : spatialLaplacian (vel u h r) t x = spatialLaplacian u t x := by simp [spatialLaplacian,hDv]
  have htime : (fun a => h (a,x)) =ᶠ[𝓝 t] 0 := hg.mono fun a ha => ha x
  have htv : (fun a => vel u h r (a,x)) =ᶠ[𝓝 t] (fun a => u (a,x)) :=
    hg.mono fun a ha => by simp [vel,ha x]
  have ht0 : temporalDerivative h t x = 0 := by
    unfold temporalDerivative
    rw [htime.fderiv_eq (𝕜 := ℝ)]
    simp
  have htv0 : temporalDerivative (vel u h r) t x = temporalDerivative u t x :=
    congrArg (fun A : ℝ →L[ℝ] DomainSpace k => A 1) (htv.fderiv_eq (𝕜 := ℝ))
  simp [linearForce,quadForce,advection,ht0,hL,hD,hg.self_of_nhds x,navierStokesResidual,htv0,hLv,hDv,congrFun hvs x]

private theorem germ_off {h : Velocity k} {a b t : ℝ}
    (hoff : ∀ t ∉ Icc a b, ∀ x, h (t,x) = 0) (ht : t ∉ Icc a b) :
    ∀ᶠ r in 𝓝 t, ∀ x, h (r,x) = 0 :=
  Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds ht) (fun r hr => hoff r hr)

theorem identical_tail {s : ℝ} {h : Velocity k} (hh : Prefix s h)
    (ν r : ℝ) (u f : Velocity k) {t : ℝ} (ht : s ≤ t) (x : DomainSpace k) :
    vel u h r (t,x) = u (t,x) ∧ compensated ν u h f r (t,x) = f (t,x) := by
  obtain ⟨a,b,_,_,hb,hoff⟩ := hh.localization
  have hg := germ_off hoff (fun (hw : t ∈ Icc a b) => (hb.trans_le ht).not_ge hw.2)
  obtain ⟨hL,hQ,_⟩ := from_germ (u := u) ν r t x hg
  simp [vel,compensated,hg.self_of_nhds x,hL,hQ]

theorem same_trace {s : ℝ} {h : Velocity k} (hh : Prefix s h) (r : ℝ) (u : Velocity k) (x : DomainSpace k) :
    vel u h r (0,x) = u (0,x) := by
  obtain ⟨a,b,ha,_,_,hoff⟩ := hh.localization
  simp [vel,hoff 0 (fun hw => ha.not_ge hw.1)]

/-- Exact tail agreement carries the same cofinal speed witnesses in any
fixed spatial region, for an arbitrary terminal time. -/
theorem cofinal_unchanged {s : ℝ} {u h : Velocity k} (hs : s < T) (hh : Prefix s h)
    (region : Set (DomainSpace k))
    (hc : ∀ t ∈ Ico (0 : ℝ) T, ∀ M : ℝ, 0 ≤ M → ∃ a ∈ Ioo t T, ∃ x ∈ region, M < ‖u (a,x)‖)
    (r : ℝ) (t : ℝ) (ht : t ∈ Ico 0 T) (M : ℝ) (hM : 0 ≤ M) :
    ∃ a ∈ Ioo t T, ∃ x ∈ region, M < ‖vel u h r (a,x)‖ := by
  have hmax : max t s ∈ Ico 0 T := ⟨ht.1.trans (le_max_left _ _), max_lt ht.2 hs⟩
  obtain ⟨a,ha,x,hx,hl⟩ := hc _ hmax M hM
  refine ⟨a,⟨(le_max_left _ _).trans_lt ha.1,ha.2⟩,x,hx,?_⟩
  rw [(identical_tail hh 0 r u 0 ((le_max_right t s).trans ha.1.le) x).1]
  exact hl

private theorem spaceSmooth {V : Velocity k} {S : Set (Point k)} (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ V S) {g : Velocity k} (hg : ContDiffOn ℝ ∞ g S) :
    ContDiffOn ℝ ∞ (fun z => spatialDerivative V z.1 z.2 (g z)) S := by
  apply ((hv.fderiv_of_isOpen hS (m := ∞) (by simp)).clm_apply
    ((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Point k => (0 : ℝ)) S).prodMk hg)).congr
  rintro ⟨t,x⟩ hz
  have hd := ((hv.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hs := hd.comp x ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
  exact congrArg (fun A : DomainSpace k →L[ℝ] DomainSpace k => A (g (t,x))) hs.fderiv

private theorem timeSmooth {v : Velocity k} {S : Set (Point k)} (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ v S) : ContDiffOn ℝ ∞ (fun z => temporalDerivative v z.1 z.2) S := by
  apply ((hv.fderiv_of_isOpen hS (m := ∞) (by simp)).clm_apply
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Point k => ((1 : ℝ), (0 : DomainSpace k))) S)).congr
  rintro ⟨t,x⟩ hz
  have hd := ((hv.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have ht := hd.comp t ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const x t))
  exact congrArg (fun A : ℝ →L[ℝ] DomainSpace k => A 1) ht.fderiv

private theorem lapSmooth {v : Velocity k} {S : Set (Point k)} (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ v S) : ContDiffOn ℝ ∞ (fun z => spatialLaplacian v z.1 z.2) S := by
  apply ContDiffOn.sum
  intro i _
  have hd : ContDiffOn ℝ ∞ (fun z => spatialDerivative v z.1 z.2 (coordinateVector i)) S :=
    spaceSmooth hS hv contDiffOn_const
  exact spaceSmooth hS hd contDiffOn_const

theorem compensated_smooth {s : ℝ} (hs : s < T) {u h f : Velocity k}
    (hu : ContDiffOn ℝ ∞ u (Ico (0 : ℝ) T ×ˢ univ)) (hh : Prefix s h)
    (hf : ContDiff ℝ ∞ f) (ν r : ℝ) : ContDiff ℝ ∞ (compensated ν u h f r) := by
  let S : Set (Point k) := Ioo (0 : ℝ) T ×ˢ univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have huS : ContDiffOn ℝ ∞ u S := hu.mono fun _ hz => ⟨⟨hz.1.1.le,hz.1.2⟩,trivial⟩
  have hhS : ContDiffOn ℝ ∞ h S := hh.smooth.contDiffOn
  have hconst (c : ℝ) : ContDiffOn ℝ ∞ (fun _ : Point k => c) S := contDiffOn_const
  have hL : ContDiffOn ℝ ∞ (linearForce ν u h) S :=
    (((timeSmooth hS hhS).sub ((hconst ν).smul (lapSmooth hS hhS))).add
      (spaceSmooth hS hhS huS)).add (spaceSmooth hS huS hhS)
  have hQ : ContDiffOn ℝ ∞ (quadForce h) S := spaceSmooth hS hhS hhS
  have hin : ContDiffOn ℝ ∞ (compensated ν u h f r) S :=
    (hf.contDiffOn.add ((hconst r).smul hL)).add ((hconst (r^2)).smul hQ)
  obtain ⟨a,b,ha,_,hb,hoff⟩ := hh.localization
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.1 ∈ Icc a b
  · exact hin.contDiffAt (hS.mem_nhds ⟨⟨ha.trans_le hz.1,hz.2.trans_lt (hb.trans hs)⟩,trivial⟩)
  · apply hf.contDiffAt.congr_of_eventuallyEq
    have hg : ∀ᶠ q : Point k in 𝓝 z, q.1 ∉ Icc a b :=
      continuous_fst.continuousAt.tendsto.eventually (isClosed_Icc.isOpen_compl.mem_nhds hz)
    filter_upwards [hg] with q hq
    obtain ⟨hL,hQ,_⟩ := from_germ (u := u) ν r q.1 q.2 (germ_off hoff hq)
    simp [compensated,hL,hQ]

private theorem force_period_at {u h f : Velocity k} (ν r t : ℝ)
    (hu : UnitPeriods (fun x => u (t,x))) (hh : UnitSpatialPeriodsOn univ h)
    (hf : UnitPeriods (fun x => f (t,x))) (x : DomainSpace k) (i : Fin (k+1)) :
    compensated ν u h f r (t,x+coordinateVector i) = compensated ν u h f r (t,x) := by
  have hp : UnitPeriods (fun x => h (t,x)) := hh t trivial
  have ht : temporalDerivative h t (x+coordinateVector i) = temporalDerivative h t x :=
    congrArg (fun g : ℝ → DomainSpace k => fderiv ℝ g t 1) (funext fun s => hh s trivial x i)
  have hlap : spatialLaplacian h t (x+coordinateVector i) = spatialLaplacian h t x := by
    unfold spatialLaplacian
    apply Finset.sum_congr rfl
    intro j _
    exact spatial_partial_periodic (spatial_partial_periodic hp j) j x i
  simp only [compensated, Pi.add_apply, Pi.smul_apply, linearForce, quadForce, advection, ht, hlap, spatialDerivative, periodic_fderiv (f := fun z => u (t,z)) hu x i, periodic_fderiv (f := fun z => h (t,z)) hp x i,
    hu x i, hp x i, hf x i]

theorem force_admissible {s : ℝ} (hs : s < T) {u h f : Velocity k} (ν r : ℝ)
    (hu : ContDiffOn ℝ ∞ u (Ico (0 : ℝ) T ×ˢ univ)) (hpu : UnitSpatialPeriodsOn (Ico 0 T) u)
    (hh : Prefix s h) (hph : UnitSpatialPeriodsOn univ h) (hf : M9_5.ForceAdmissible f) :
    M9_5.ForceAdmissible (compensated ν u h f r) := by
  obtain ⟨a,b,ha,hab,hbs,hoff⟩ := hh.localization
  have hbase (t : ℝ) (ht : t ∉ Icc a b) (x : DomainSpace k) :
      compensated ν u h f r (t,x) = f (t,x) := by
    obtain ⟨hL,hQ,_⟩ := from_germ (u := u) ν r t x (germ_off hoff ht)
    simp [compensated,hL,hQ]
  refine ⟨compensated_smooth hs hu hh hf.smooth ν r, ?_, ?_⟩
  · intro t _ x i
    by_cases ht : t ∈ Icc a b
    · exact force_period_at ν r t (hpu _ ⟨ha.le.trans ht.1,ht.2.trans_lt (hbs.trans hs)⟩)
        hph (hf.periods t trivial) x i
    · rw [hbase t ht,hbase t ht,hf.periods t trivial x i]
  · obtain ⟨c,d,hc,hcd,hd⟩ := hf.support_time
    refine ⟨min a c,max b d,lt_min ha hc,(min_le_right a c).trans_lt (hcd.trans_le (le_max_right b d)),?_⟩
    intro t ht x
    have hab' : t ∉ Icc a b := fun hw => ht ⟨(min_le_left _ _).trans hw.1,hw.2.trans (le_max_left _ _)⟩
    have hcd' : t ∉ Icc c d := fun hw => ht ⟨(min_le_right _ _).trans hw.1,hw.2.trans (le_max_right _ _)⟩
    exact (hbase t hab' x).trans (hd t hcd' x)

def corrected (b : M9_5.Flow k) (h : Velocity k) (r : ℝ) : M9_5.Flow k :=
  ⟨b.ν,vel b.u h r,b.p,compensated b.ν b.u h b.f r⟩

private theorem slice {V : Velocity k} {S : Set ℝ} (hv : ContDiffOn ℝ ∞ V (S ×ˢ univ))
    {t : ℝ} (ht : t ∈ S) : ContDiff ℝ ∞ (fun x => V (t,x)) :=
  hv.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)

structure EuclideanFront (T : ℝ) (b : M9_5.Flow k) : Prop where
  smooth_u : ContDiffOn ℝ ∞ b.u (Ico (0 : ℝ) T ×ˢ univ)
  smooth_p : ContDiffOn ℝ ∞ b.p (Ico (0 : ℝ) T ×ˢ univ)
  solenoidal : ∀ t ∈ Ico 0 T, ∀ x, spatialDivergence b.u t x = 0
  momentum : ∀ t ∈ Ico 0 T, ∀ x, navierStokesResidual b.ν b.u b.p t x = b.f (t,x)

theorem euclidean_corrected {s : ℝ} {b : M9_5.Flow k}
    (hb : EuclideanFront T b) {h : Velocity k} (hh : Prefix s h) (r : ℝ) :
    EuclideanFront T (corrected b h r) := by
  have hr : ContDiff ℝ ∞ (r • h) := (contDiff_const : ContDiff ℝ ∞
    (fun _ : Point k => r)).smul hh.smooth
  have hslice (t : ℝ) : ContDiff ℝ ∞ (fun x => h (t,x)) := hh.smooth.comp
    (contDiff_const.prodMk (contDiff_id : ContDiff ℝ ∞ (id : DomainSpace k → DomainSpace k)))
  refine ⟨hb.smooth_u.add hr.contDiffOn, hb.smooth_p, ?_, ?_⟩
  · intro t ht x
    change spatialDivergence (vel b.u h r) t x = 0
    unfold spatialDivergence
    simp only [Dvel r (slice hb.smooth_u ht) (hslice t), _root_.add_apply, _root_.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib, ←Finset.smul_sum]
    change spatialDivergence b.u t x + r • spatialDivergence h t x = 0
    rw [hb.solenoidal t ht x,hh.solenoidal t x,smul_zero,add_zero]
  · intro t ht x
    obtain ⟨a,c,ha,_,_,hoff⟩ := hh.localization
    by_cases hw : t ∈ Icc a c
    · have hpos : 0 < t := ha.trans_le hw.1
      have hU : ContDiffAt ℝ ∞ b.u (t,x) := hb.smooth_u.contDiffAt
        (prod_mem_nhds (Ico_mem_nhds hpos ht.2) univ_mem)
      have hd := (hU.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      have hh' := (hh.smooth.contDiffAt (x := (t,x))).comp t (contDiffAt_id.prodMk contDiffAt_const)
      exact (residual_polynomial b.p b.ν r t x (slice hb.smooth_u ht) (hslice t) hd
        (hh'.differentiableAt (by simp))).trans (by rw [hb.momentum t ht x]; rfl)
    · obtain ⟨hL,hQ,hm⟩ := from_germ (u := b.u) b.ν r t x (germ_off hoff hw)
      change navierStokesResidual b.ν (vel b.u h r) b.p t x = compensated b.ν b.u h b.f r (t,x)
      simp [hm, hb.momentum t ht x,compensated,hL,hQ]

theorem corrected_solves {s : ℝ} {b : M9_5.Flow k}
    (hb : M9_5.SolvesOn b (Ico 0 T) (Ico 0 T)) {h : Velocity k} (hh : Prefix s h)
    (hph : UnitSpatialPeriodsOn univ h) (r : ℝ) :
    M9_5.SolvesOn (corrected b h r) (Ico 0 T) (Ico 0 T) := by
  have hf : EuclideanFront T b := ⟨hb.smooth_u,hb.smooth_p,hb.div_free,hb.momentum⟩
  have hc := euclidean_corrected hf hh r
  refine ⟨hc.smooth_u,hc.smooth_p,?_,hb.periods_p,hc.solenoidal,hc.momentum⟩
  intro t ht x i
  simp [corrected,vel,hb.periods_u t ht x i,hph t trivial x i]

theorem velocity_injective {u h : Velocity k} (hn : h ≠ 0) : Function.Injective (vel u h) := by
  intro r q heq
  have he : r • h = q • h := add_left_cancel heq
  have hz : (r-q) • h = 0 := by rw [sub_smul,he,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)

private theorem agree_on_prefix {a b : M9_5.Flow k} {bnd : ℝ} (hbnd : bnd < T)
    (hν : 0 ≤ a.ν) (hν' : b.ν = a.ν) (hf : b.f = a.f) (htrace : ∀ x, b.u (0,x) = a.u (0,x))
    (ha : M9_5.SolvesOn a (Ico 0 T) (Ico 0 T)) (hb : M9_5.SolvesOn b (Ico 0 T) (Ico 0 T)) :
    ∀ t ∈ Icc 0 bnd, ∀ x, b.u (t,x) = a.u (t,x) := by
  have hS : Icc (0 : ℝ) bnd ⊆ Ico 0 T := fun t ht => ⟨ht.1,ht.2.trans_lt hbnd⟩
  have hP : Ioo (0 : ℝ) bnd ⊆ Ico 0 T := fun t ht => ⟨ht.1.le,ht.2.trans hbnd⟩
  exact classical_uniqueness_on_Icc (f := a.f) hν
    (hb.smooth_u.mono (prod_mono_left hS)) (ha.smooth_u.mono (prod_mono_left hS))
    (hb.smooth_p.mono (prod_mono_left hS)) (ha.smooth_p.mono (prod_mono_left hS))
    (fun t ht => hb.periods_u _ (hS ht)) (fun t ht => ha.periods_u _ (hS ht))
    (fun t ht => hb.periods_p _ (hS ht)) (fun t ht => ha.periods_p _ (hS ht))
    (fun t ht => hb.div_free _ (hP ht)) (fun t ht => ha.div_free _ (hP ht))
    (fun t ht x => by simpa only [←hν',←hf] using hb.momentum _ (hP ht) x)
    (fun t ht => ha.momentum _ (hP ht)) htrace

/-- Distinct compact-time prefixes yield different forces on the actual
periodic NSE. The energy comparison uses the common initial state. -/
theorem periodic_force_injective {s : ℝ} (hs : s < T) {b : M9_5.Flow k} (hν : 0 ≤ b.ν)
    (hb : M9_5.SolvesOn b (Ico 0 T) (Ico 0 T)) {h : Velocity k} (hh : Prefix s h)
    (hph : UnitSpatialPeriodsOn univ h) (hne : h ≠ 0) :
    Function.Injective (compensated b.ν b.u h b.f) := by
  intro r q heq
  apply velocity_injective (u := b.u) hne
  funext z
  obtain ⟨a,c,ha,_,hc,hoff⟩ := hh.localization
  by_cases ht : z.1 ∈ Icc a c
  · have eqslab := agree_on_prefix (a := corrected b h q) (b := corrected b h r) hs hν rfl heq
      (fun x => (same_trace hh r b.u x).trans (same_trace hh q b.u x).symm)
      (corrected_solves hb hh hph q) (corrected_solves hb hh hph r)
    exact eqslab z.1 ⟨ha.le.trans ht.1,ht.2.trans hc.le⟩ z.2
  · simp [vel,hoff _ ht z.2]

private theorem grad_smooth {S : Set (Point k)} (hS : IsOpen S) {u : Velocity k}
    (hu : ContDiffOn ℝ ∞ u S) : ContDiffOn ℝ ∞ (fun z => M9_5.gradSquare u z.1 z.2) S := by
  apply ContDiffOn.sum
  intro i _
  exact (spaceSmooth hS hu (contDiffOn_const (c := coordinateVector i))).norm_sq ℝ

theorem finite_cell_bounds {s : ℝ} (hs : s < T) {u h : Velocity k} (r : ℝ)
    (hu : ContDiffOn ℝ ∞ u (Ico (0 : ℝ) T ×ˢ univ)) (hh : Prefix s h)
    (hb : BoundsOn T (coordinateChart k) (unitCellMeasure k) u) :
    BoundsOn T (coordinateChart k) (unitCellMeasure k) (vel u h r) := by
  obtain ⟨a,b,ha,_,hb',hoff⟩ := hh.localization
  let v := vel u h r
  let S : Set (Point k) := Ioo (0 : ℝ) T ×ˢ univ
  have hv : ContDiffOn ℝ ∞ v (Ico (0 : ℝ) T ×ˢ univ) :=
    hu.add ((contDiff_const : ContDiff ℝ ∞ (fun _ : Point k => r)).smul hh.smooth).contDiffOn
  have hvS : ContDiffOn ℝ ∞ v S := hv.mono fun _ hz => ⟨⟨hz.1.1.le,hz.1.2⟩,trivial⟩
  have hsub : Icc a b ×ˢ (univ : Set (DomainSpace k)) ⊆ S :=
    fun z hz => ⟨⟨ha.trans_le hz.1.1,hz.1.2.trans_lt (hb'.trans hs)⟩,trivial⟩
  let K (t : ℝ) := cubeIntegral (fun x => ‖v (t,x)‖ ^ 2)
  let D (t : ℝ) := cubeIntegral (fun x => M9_5.gradSquare v t x)
  let D₀ (t : ℝ) := cubeIntegral (fun x => M9_5.gradSquare u t x)
  have hcK : ContinuousOn K (Icc a b) := cubeIntegral_continuousOn_Icc
    (((hvS.norm_sq ℝ).mono hsub).continuousOn)
  have hcD : ContinuousOn D (Icc a b) := cubeIntegral_continuousOn_Icc
    (((grad_smooth (isOpen_Ioo.prod isOpen_univ) hvS).mono hsub).continuousOn)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcK
  obtain ⟨E,hE,hbound⟩ := hb.kinetic
  have off (t : ℝ) (ht : t ∉ Icc a b) : (fun x => v (t,x)) = (fun x => u (t,x)) :=
    funext fun x => by simp [v,vel,hoff t ht x]
  have gradOff (t : ℝ) (ht : t ∉ Icc a b) (x : DomainSpace k) :
      M9_5.gradSquare v t x = M9_5.gradSquare u t x := by simp [M9_5.gradSquare, spatialDerivative,off t ht]
  refine ⟨⟨max E B,hE.trans (le_max_left _ _),?_⟩,?_,?_⟩
  · intro t ht
    have hc := (slice hv ht).norm_sq ℝ
    refine ⟨integrable_cube hc.continuous,?_⟩
    change K t ≤ max E B
    by_cases hw : t ∈ Icc a b
    · exact (le_abs_self _).trans ((hB t hw).trans (le_max_right E B))
    · have hK : K t = cubeIntegral (fun x => ‖u (t,x)‖ ^ 2) := by
        unfold K
        simp_rw [congrFun (off t hw)]
      exact hK.le.trans (((hbound t ht).2).trans (le_max_left E B))
  · intro t ht
    apply integrable_cube
    apply continuous_finsetSum
    intro i _
    exact ((spatial_partial_contDiff (slice hv ht) i).norm_sq ℝ).continuous
  · change IntegrableOn D (Ioo (0 : ℝ) T) volume
    have hout : IntegrableOn D (Ioo 0 T \ Icc a b) volume := by
      have hb₀ : IntegrableOn D₀ (Ioo (0 : ℝ) T \ Icc a b) volume :=
        hb.dissipation.mono_set sdiff_subset
      apply hb₀.congr_fun _ (measurableSet_Ioo.diff measurableSet_Icc)
      intro t ht
      simp [D,D₀,gradOff t ht.2]
    have hall := hcD.integrableOn_Icc.union hout
    exact hall.mono_set (fun t ht => by by_cases h : t ∈ Icc a b; exact Or.inl h; exact Or.inr ⟨ht,h⟩)

private def physicalPrefixContext (s : ℝ) (b : M9_5.Flow k) (h : Velocity k)
    (admit energy compactNonzero : Velocity k → Prop) : Context (Velocity k) where
  base := b.u
  correction := h
  baseForce := b.f
  linearTerm := linearForce b.ν b.u h
  quadraticTerm := quadForce h
  velocity := vel b.u h
  force := compensated b.ν b.u h b.f
  tail v z := if s ≤ z.1 then v z else 0
  trace v z := v (0,z.2)
  admissible := admit
  finiteEnergy := energy
  compactNonzero := compactNonzero

def periodicContext (T s : ℝ) (b : M9_5.Flow k) (h : Velocity k) : Context (Velocity k) :=
  physicalPrefixContext s b h M9_5.ForceAdmissible (BoundsOn T (coordinateChart k) (unitCellMeasure k))
    (fun v => Prefix s v ∧ v ≠ 0)

private theorem prefix_identities {s : ℝ} (b : M9_5.Flow k) {h : Velocity k} (hh : Prefix s h)
    (admit energy compactNonzero : Velocity k → Prop) :
    step1 (physicalPrefixContext s b h admit energy compactNonzero) := by
  intro r
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · funext z
    by_cases ht : s ≤ z.1
    · simpa [physicalPrefixContext,ht] using (identical_tail hh b.ν r b.u b.f ht z.2).1
    · simp [physicalPrefixContext,ht]
  · funext z
    by_cases ht : s ≤ z.1
    · simpa [physicalPrefixContext,ht] using (identical_tail hh b.ν r b.u b.f ht z.2).2
    · simp [physicalPrefixContext,ht]
  · exact funext fun z => same_trace hh r b.u z.2

/-- On every finite-dimensional unit torus, arbitrary nonzero solenoidal
compact-time prefixes of a matched preterminal seed give an injective
family of smooth prescribed forces with the same tail and zero correction
to the initial trace. -/
theorem periodicPrefixConclusion {s : ℝ} (hs : s < T) {b : M9_5.Flow k}
    (hν : 0 ≤ b.ν) (hb : M9_5.SolvesOn b (Ico 0 T) (Ico 0 T))
    (hf : M9_5.ForceAdmissible b.f) (he : BoundsOn T (coordinateChart k) (unitCellMeasure k) b.u)
    {h : Velocity k} (hh : Prefix s h) (hph : UnitSpatialPeriodsOn univ h) :
    conclusion (periodicContext T s b h) := by
  refine ⟨?_,?_,?_⟩
  · exact prefix_identities b hh _ _ _
  · rintro ⟨_,hne⟩
    exact ⟨velocity_injective hne,periodic_force_injective hs hν hb hh hph hne⟩
  · intro r
    exact ⟨force_admissible hs b.ν r hb.smooth_u hb.periods_u hh hph hf,
      finite_cell_bounds hs r hb.smooth_u hh he⟩

/-- A single compact spatial set contains the correction for every time. -/
def SpatiallyCompact (h : Velocity k) : Prop :=
  ∃ K : Set (DomainSpace k), IsCompact K ∧ ∀ t x, x ∉ K → h (t,x) = 0

private theorem fixed_slice {K : Set (DomainSpace k)} (hK : IsCompact K) {v : Velocity k}
    (hoff : ∀ t x, x ∉ K → v (t,x) = 0) (t : ℝ) : HasCompactSupport (fun x => v (t,x)) := by
  apply HasCompactSupport.intro hK
  exact hoff t

private theorem whole_rate_estimate {ν B t : ℝ} (hν : 0 ≤ ν) {z u v : Velocity k}
    (hz : ContDiff ℝ ∞ (fun x => z (t,x))) (hu : ContDiff ℝ ∞ (fun x => u (t,x)))
    (hv : ContDiff ℝ ∞ (fun x => v (t,x))) (hcz : HasCompactSupport (fun x => z (t,x)))
    (hdv : ∀ x, spatialDivergence v t x = 0)
    (hB : ∀ x, z (t,x) ≠ 0 → ‖spatialDerivative u t x‖ ≤ B)
    (heq : ∀ x, temporalDerivative z t x = ν • spatialLaplacian z t x -
      spatialDerivative u t x (z (t,x)) - spatialDerivative z t x (v (t,x))) :
    (∫ x, 2 * ⟪z (t,x),temporalDerivative z t x⟫_ℝ) ≤
      (2*B) * ∫ x, ‖z (t,x)‖^2 := by
  let L (x : DomainSpace k) := ⟪z (t,x),spatialLaplacian z t x⟫_ℝ
  let C (x : DomainSpace k) := ⟪z (t,x),spatialDerivative u t x (z (t,x))⟫_ℝ
  let A (x : DomainSpace k) := ⟪z (t,x),spatialDerivative z t x (v (t,x))⟫_ℝ
  have hL : Integrable L := integrable_inner_left hz.continuous (spatialLaplacian_contDiff hz).continuous hcz
  have hC : Integrable C := integrable_inner_left hz.continuous
    (((hu.fderiv_right (m := ∞) (by simp)).clm_apply hz).continuous) hcz
  have hA : Integrable A := integrable_inner_left hz.continuous
    (((hz.fderiv_right (m := ∞) (by simp)).clm_apply hv).continuous) hcz
  have hAe : ∫ x, A x = 0 := integral_transport_energy_zero hz hv hcz hdv
  have hLe : ∫ x, L x ≤ 0 := by
    rw [show (∫ x, L x) = _ from integral_laplacian_energy hz hcz]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ => integral_nonneg (fun _ => sq_nonneg _))
  have hCe : -(∫ x, C x) ≤ B * (∫ x, ‖z (t,x)‖^2) := by
    rw [←integral_neg, ←integral_const_mul]
    apply integral_mono hC.neg ((integrable_norm_sq hz.continuous hcz).const_mul B)
    intro x
    by_cases hw : z (t,x) = 0
    · simp [C,hw]
    · exact nonlinear_energy_bound _ _ (hB x hw)
  have he (x : DomainSpace k) : ⟪z (t,x),temporalDerivative z t x⟫_ℝ = ν * L x - C x - A x := by
    rw [heq,inner_sub_right,inner_sub_right,real_inner_smul_right]
  simp_rw [he]
  rw [integral_const_mul,integral_sub (f := fun x => ν * L x - C x) (g := A) ((hL.const_mul ν).sub hC) hA,integral_sub (hL.const_mul ν) hC,
    integral_const_mul,hAe,sub_zero]
  have hnon := mul_nonpos_of_nonneg_of_nonpos hν hLe
  linarith

/-- Relative uniqueness for two same-pressure solutions when their
difference has fixed compact support. No spatial decay condition on the
background velocity or its gradient outside that support is used. -/
theorem compact_difference_unique {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν)
    {u v : Velocity k} {p : Pressure k} (hu : ContDiffOn ℝ ∞ u (slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (slab 0 T)) (hp : ContDiffOn ℝ ∞ p (slab 0 T))
    (hz : ContDiff ℝ ∞ (u-v)) (hK : SpatiallyCompact (u-v))
    (hdv : ∀ t ∈ Ioo 0 T, ∀ x, spatialDivergence v t x = 0)
    (hEq : ∀ t ∈ Ioo 0 T, ∀ x, navierStokesResidual ν u p t x = navierStokesResidual ν v p t x)
    (h0 : ∀ x, u (0,x) = v (0,x)) : ∀ t ∈ Icc 0 T, ∀ x, u (t,x) = v (t,x) := by
  let z := u-v
  let E (t : ℝ) := ∫ x, ‖z (t,x)‖ ^ 2
  let R (t : ℝ) := ∫ x, 2 * ⟪z (t,x),temporalDerivative z t x⟫_ℝ
  obtain ⟨K,hK,hoff⟩ := hK
  obtain ⟨B,hBpos,hB⟩ := exists_gradient_bound hT hu hK
  have hzc : ∀ t, HasCompactSupport (fun x => z (t,x)) := fixed_slice hK hoff
  have hsZ (t : ℝ) : ContDiff ℝ ∞ (fun x => z (t,x)) :=
    hz.comp (contDiff_const.prodMk contDiff_id)
  have hc : ContinuousOn E (Icc 0 T) := CompactPrefix.continuousOn_integral hK
    (F := fun z' => ‖z z'‖ ^ 2) (hz.norm_sq ℝ).continuous.continuousOn
    (fun t _ x hx => by simp [z,hoff t x hx])
  have hi : E 0 = 0 := by simp [E,z,h0]
  have hder {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt E (R t) t := by
    refine CompactPrefix.hasDerivAt_integral_of_contDiffOn_of_hasDerivAt (F := fun z' => ‖z z'‖ ^ 2)
      (G := fun x => 2 * ⟪z (t,x),temporalDerivative z t x⟫_ℝ) hK
      ((hz.norm_sq ℝ).of_le (by norm_num)).contDiffOn ?_ ht ?_
    · intro r hr x hx
      simp [z,hoff r x hx]
    · intro x
      exact energy_density_derivative ((hz.comp (contDiff_id.prodMk
        (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => x)))).differentiable (by simp) t)
  have hrate (t : ℝ) (ht : t ∈ Ioo 0 T) : R t ≤ (2*B)*E t := by
    have hc' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2.le⟩
    apply whole_rate_estimate (u := u) (v := v) hν (hsZ t)
      (spatial_smooth hu hc') (spatial_smooth hv hc') (hzc t) (hdv t ht)
    · intro x hx
      exact hB t hc' x (by by_contra hn; exact hx (hoff t x hn))
    · intro x
      have hh := difference_equation (spatial_smooth hu hc') (spatial_smooth hv hc')
        (spatial_smooth hp hc') (spatial_smooth hp hc') (time_differentiable_at_interior hu ht x)
        (time_differentiable_at_interior hv ht x) (hEq t ht x)
      simpa [pressureGradient,z] using hh
  have hzero := gronwall_zero hT.le hc hi (fun t _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun t ht => hder ht) hrate
  intro t ht x
  have hint := integrable_norm_sq (hsZ t).continuous (hzc t)
  have hAE : (fun y => ‖z (t,y)‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp (hzero t ht)
  have hall := (Continuous.ae_eq_iff_eq volume ((hsZ t).continuous.norm.pow 2) continuous_const).mp hAE
  have hx := congrFun hall x
  change ‖u (t,x)-v (t,x)‖^2 = (0 : ℝ) at hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u (t,x)-v (t,x))]))

theorem whole_force_injective {s : ℝ} (hs : s < T) {b : M9_5.Flow k} (hν : 0 ≤ b.ν)
    (hb : EuclideanFront T b) {h : Velocity k} (hh : Prefix s h)
    (hK : SpatiallyCompact h) (hne : h ≠ 0) : Function.Injective (compensated b.ν b.u h b.f) := by
  intro r q heq
  let R := corrected b h r
  let Q := corrected b h q
  have hr := euclidean_corrected hb hh r
  have hq := euclidean_corrected hb hh q
  obtain ⟨a,c,ha,hac,hcs,hoff⟩ := hh.localization
  have hS : Icc (0 : ℝ) s ×ˢ (univ : Set (DomainSpace k)) ⊆ Ico 0 T ×ˢ univ :=
    fun z hz => ⟨⟨hz.1.1,hz.1.2.trans_lt hs⟩,trivial⟩
  have hd : R.u - Q.u = (r-q) • h := by
    change (b.u + r • h) - (b.u + q • h) = (r-q) • h
    rw [sub_smul]
    abel
  have hdiff : ContDiff ℝ ∞ (R.u - Q.u) := hd ▸ (contDiff_const :
    ContDiff ℝ ∞ (fun _ : Point k => r-q)).smul hh.smooth
  have hcompact : SpatiallyCompact (R.u-Q.u) := by
    obtain ⟨K,hK,hsupp⟩ := hK
    exact ⟨K,hK, fun t x hx => by rw [hd]; simp [hsupp t x hx]⟩
  have hA := compact_difference_unique (u := R.u) (v := Q.u) (p := b.p) (ha.trans_le hac |>.trans hcs)
    hν (hr.smooth_u.mono hS) (hq.smooth_u.mono hS) (hb.smooth_p.mono hS) hdiff hcompact
    (fun t ht => hq.solenoidal t ⟨ht.1.le,ht.2.trans hs⟩)
    (fun t ht x => (hr.momentum t ⟨ht.1.le,ht.2.trans hs⟩ x).trans
      ((congrFun heq (t,x)).trans (hq.momentum t ⟨ht.1.le,ht.2.trans hs⟩ x).symm))
    (fun x => (same_trace hh r b.u x).trans (same_trace hh q b.u x).symm)
  apply velocity_injective (u := b.u) hne
  funext z
  by_cases ht : z.1 ∈ Icc a c
  · exact hA z.1 ⟨ha.le.trans ht.1,ht.2.trans hcs.le⟩ z.2
  · simp [vel,hoff _ ht z.2]

private theorem force_space_off {K : Set (DomainSpace k)} (hK : IsClosed K) {h : Velocity k}
    (hoff : ∀ t x, x ∉ K → h (t,x) = 0) (u f : Velocity k) (ν r t : ℝ) (x : DomainSpace k)
    (hx : x ∉ K) : compensated ν u h f r (t,x) = f (t,x) := by
  have g : (fun y => h (t,y)) =ᶠ[𝓝 x] 0 :=
    (hK.isOpen_compl.mem_nhds hx : Kᶜ ∈ 𝓝 x) |> fun hw => Filter.mem_of_superset hw (fun y hy => hoff t y hy)
  have Dg : (fun y => spatialDerivative h t y) =ᶠ[𝓝 x] 0 := by
    simpa [spatialDerivative] using g.fderiv (𝕜 := ℝ)
  have gL : spatialLaplacian h t x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have gh : (fun y => spatialDerivative h t y (coordinateVector i)) =ᶠ[𝓝 x] 0 :=
      Dg.mono fun y hy => congrArg (fun A : DomainSpace k →L[ℝ] DomainSpace k => A (coordinateVector i)) hy
    simp [gh.fderiv_eq (𝕜 := ℝ)]
  have gT : temporalDerivative h t x = 0 := by
    have gh : (fun t => h (t,x)) = 0 := funext fun a => hoff a x hx
    simp [temporalDerivative,gh]
  simp [compensated,linearForce,quadForce,advection,hoff t x hx,Dg.self_of_nhds,gL,gT]

def jet (N n : ℕ) (f : Velocity k) (z : Point k) : ℝ :=
  (1 + ‖z.2‖)^N * ‖iteratedFDeriv ℝ n f z‖

structure WholeForce (f : Velocity k) : Prop where
  smooth : ContDiff ℝ ∞ f
  schwartz : ∀ N n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, jet N n f z ≤ C
  time_support : ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ t ∉ Icc a b, ∀ x, f (t,x) = 0

theorem whole_force_admissible {s : ℝ} (hs : s < T) {u h f : Velocity k} (ν r : ℝ)
    (hu : ContDiffOn ℝ ∞ u (Ico (0 : ℝ) T ×ˢ univ)) (hh : Prefix s h)
    (hcompact : SpatiallyCompact h) (hf : WholeForce f) : WholeForce (compensated ν u h f r) := by
  let F := compensated ν u h f r
  have hF := compensated_smooth hs hu hh hf.smooth ν r
  obtain ⟨a,b,ha,hab,hbs,hoff⟩ := hh.localization
  obtain ⟨K,hK,hsupp⟩ := hcompact
  have htime (t : ℝ) (ht : t ∉ Icc a b) (x : DomainSpace k) : F (t,x) = f (t,x) := by
    obtain ⟨hL,hQ,_⟩ := from_germ (u := u) ν r t x (germ_off hoff ht)
    simp [F,compensated,hL,hQ]
  let P := Icc a b ×ˢ K
  have hP : IsCompact P := isCompact_Icc.prod hK
  have hEq (z : Point k) (hz : z ∉ P) : F z = f z := by
    by_cases hz' : z.1 ∈ Icc a b
    · exact force_space_off hK.isClosed hsupp u f ν r z.1 z.2 (fun hc => hz ⟨hz',hc⟩)
    · exact htime z.1 hz' z.2
  refine ⟨hF, ?_, ?_⟩
  · intro N n
    obtain ⟨C,hC,hc⟩ := hf.schwartz N n
    have hcont : Continuous (jet N n F) :=
      ((continuous_const.add continuous_snd.norm).pow N).mul
        ((hF.continuous_iteratedFDeriv (m := n) (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n).le).norm)
    obtain ⟨B,hB⟩ := hP.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C B,hC.trans (le_max_left _ _),?_⟩
    intro z
    by_cases hz : z ∈ P
    · exact (le_abs_self _).trans ((hB z hz).trans (le_max_right _ _))
    · have hG : F =ᶠ[𝓝 z] f :=
        Filter.mem_of_superset (hP.isClosed.isOpen_compl.mem_nhds hz) hEq
      have h := (hG.iteratedFDeriv ℝ n).self_of_nhds
      change jet N n F z ≤ _
      unfold jet
      rw [h]
      exact (hc z).trans (le_max_left _ _)
  · obtain ⟨c,d,hc,hcd,hd⟩ := hf.time_support
    refine ⟨min a c,max b d,lt_min ha hc,(min_le_right a c).trans_lt (hcd.trans_le (le_max_right b d)),?_⟩
    intro t ht x
    have hab' : t ∉ Icc a b := fun hw => ht ⟨(min_le_left _ _).trans hw.1,hw.2.trans (le_max_left _ _)⟩
    have hcd' : t ∉ Icc c d := fun hw => ht ⟨(min_le_right _ _).trans hw.1,hw.2.trans (le_max_right _ _)⟩
    exact (htime t hab' x).trans (hd t hcd' x)

private theorem integral_of_change {s : ℝ} (hs : s < T) {u h : Velocity k}
    (hh : Prefix s h) (hcompact : SpatiallyCompact h) (r : ℝ)
    {A : Velocity k → Point k → ℝ}
    (hcont : ContinuousOn (fun z => A (vel u h r) z - A u z) (Ioo (0 : ℝ) T ×ˢ univ))
    (hcongr : ∀ t x, (fun y => vel u h r (t,y)) =ᶠ[𝓝 x] (fun y => u (t,y)) →
      A (vel u h r) (t,x) = A u (t,x)) :
    let G (z : Point k) := A (vel u h r) z - A u z
    (∀ t, Integrable (fun x => G (t,x))) ∧ Continuous (fun t => ∫ x, G (t,x)) := by
  intro G
  obtain ⟨a,b,ha,_,hb,htime⟩ := hh.localization
  obtain ⟨K,hK,hsupp⟩ := hcompact
  have tzero (t : ℝ) (ht : t ∉ Icc a b) (x : DomainSpace k) : G (t,x) = 0 := by
    exact sub_eq_zero.mpr (hcongr t x (Eventually.of_forall (fun y => by simp [vel,htime t ht y])))
  have xzero (t : ℝ) (x : DomainSpace k) (hx : x ∉ K) : G (t,x) = 0 := by
    apply sub_eq_zero.mpr (hcongr t x ?_)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [vel,hsupp t y hy]
  have hc : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z.1 ∈ Icc a b
    · exact hcont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨⟨ha.trans_le hz.1,hz.2.trans_lt (hb.trans hs)⟩,trivial⟩)
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      have g : ∀ᶠ z' : Point k in 𝓝 z, z'.1 ∉ Icc a b :=
        continuous_fst.continuousAt.tendsto.eventually (isClosed_Icc.isOpen_compl.mem_nhds hz)
      exact g.mono fun y hy => tzero y.1 hy y.2
  refine ⟨fun t => CompactPrefix.integrable_slice (s := univ) hK hc.continuousOn
    (fun t _ => xzero t) trivial, ?_⟩
  apply continuousOn_univ.mp
  exact CompactPrefix.continuousOn_integral hK hc.continuousOn (fun t _ => xzero t)

theorem whole_energy_bounds {s : ℝ} (hs : s < T) {u h : Velocity k} (r : ℝ)
    (hu : ContDiffOn ℝ ∞ u (Ico (0 : ℝ) T ×ˢ univ)) (hh : Prefix s h)
    (hcompact : SpatiallyCompact h) (bounds : BoundsOn T id volume u) :
    BoundsOn T id volume (vel u h r) := by
  let v := vel u h r
  let K (v : Velocity k) (z : Point k) := ‖v z‖ ^ 2
  let D (v : Velocity k) (z : Point k) := M9_5.gradSquare v z.1 z.2
  let S : Set (Point k) := Ioo (0 : ℝ) T ×ˢ univ
  have huS : ContDiffOn ℝ ∞ u S := hu.mono fun _ hz => ⟨⟨hz.1.1.le,hz.1.2⟩,trivial⟩
  have hvS : ContDiffOn ℝ ∞ v S := huS.add ((contDiff_const :
    ContDiff ℝ ∞ (fun _ : Point k => r)).smul hh.smooth).contDiffOn
  obtain ⟨hiK,hcK⟩ := integral_of_change hs hh hcompact r (A := K)
    ((hvS.norm_sq ℝ).sub (huS.norm_sq ℝ)).continuousOn
    (fun t x hh => congrArg (fun y : DomainSpace k => ‖y‖^2) hh.self_of_nhds)
  have heqD (t : ℝ) (x : DomainSpace k) (g : (fun y => v (t,y)) =ᶠ[𝓝 x] (fun y => u (t,y))) :
      D v (t,x) = D u (t,x) := by simp [D,M9_5.gradSquare,spatialDerivative,g.fderiv_eq (𝕜 := ℝ)]
  obtain ⟨hiD,hcD⟩ := integral_of_change hs hh hcompact r (A := D)
    ((grad_smooth (isOpen_Ioo.prod isOpen_univ) hvS).sub
      (grad_smooth (isOpen_Ioo.prod isOpen_univ) huS)).continuousOn heqD
  have split (A : Velocity k → Point k → ℝ) (t : ℝ) :
      (fun x => A v (t,x)) = (fun x => A u (t,x) + (A v (t,x) - A u (t,x))) := by ext; ring
  obtain ⟨E,hE,hbound⟩ := bounds.kinetic
  obtain ⟨B,hBpos,hB⟩ := (isCompact_Icc.image_of_continuousOn (hcK.continuousOn
    (s := Icc (0 : ℝ) T))).isBounded.exists_pos_norm_le
  refine ⟨⟨E+B,add_nonneg hE hBpos.le,?_⟩,?_,?_⟩
  · intro t ht
    obtain ⟨hi,he⟩ := hbound t ht
    change Integrable (fun x => K v (t,x)) ∧ (∫ x, K v (t,x)) ≤ E + B
    rw [split K t]
    refine ⟨hi.add (hiK t),?_⟩
    rw [integral_add (f := fun x => K u (t,x)) (g := fun x => K v (t,x) - K u (t,x)) hi (hiK t)]
    apply add_le_add he
    exact (le_abs_self _).trans (hB _ ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩)
  · intro t ht
    change Integrable (fun x => D v (t,x))
    rw [split D t]
    exact (bounds.spatial t ht).add (hiD t)
  · have hhD : IntegrableOn (fun t => (∫ x, D u (t,x)) + ∫ x, D v (t,x) - D u (t,x))
        (Ioo (0 : ℝ) T) volume :=
      bounds.dissipation.add (hcD.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    apply hhD.congr_fun _ measurableSet_Ioo
    intro t ht
    change _ = ∫ x, D v (t,x)
    conv_rhs => rw [split D t]
    exact (integral_add (bounds.spatial t ⟨ht.1.le,ht.2⟩) (hiD t)).symm

def wholeContext (T s : ℝ) (b : M9_5.Flow k) (h : Velocity k) : Context (Velocity k) :=
  physicalPrefixContext s b h WholeForce (BoundsOn T id volume)
    (fun v => SpatiallyCompact v ∧ Prefix s v ∧ v ≠ 0)

/-- On Euclidean space, compact spatial localization of the correction
gives relative uniqueness without any assumption of periodicity or global
boundedness of the background gradient. The corrected forces retain every
weighted spacetime derivative bound and compact positive-time support. -/
theorem wholePrefixConclusion {s : ℝ} (hs : s < T) {b : M9_5.Flow k}
    (hν : 0 ≤ b.ν) (hb : EuclideanFront T b)
    (hf : WholeForce b.f) (he : BoundsOn T id volume b.u)
    {h : Velocity k} (hh : Prefix s h) (hcompact : SpatiallyCompact h) :
    conclusion (wholeContext T s b h) := by
  refine ⟨?_,?_,?_⟩
  · exact prefix_identities b hh _ _ _
  · rintro ⟨_,_,hne⟩
    exact ⟨velocity_injective hne,whole_force_injective hs hν hb hh hcompact hne⟩
  · intro r
    exact ⟨whole_force_admissible hs b.ν r hb.smooth_u hh hcompact hf,
      whole_energy_bounds hs r hb.smooth_u hh hcompact he⟩

end

end AttackOnStokes.Bridges.M9_7
