import Spine.Bridges.SobolevChart
import Spine.Bridges.FrechetTower
import Spine.Bridges.M4_2
import Spine.Bridges.M4_3
import Spine.Bridges.M2_1
import Spine.Bridges.M5_1

/-! # M5.2 · GGH_NATIVE_SMOOTH_ATLAS_RESPONSE

Scope. On every safe level Fᵣ is the same quadratic equation under the distributional
inclusions. Lᵣ,u has bounded inverse, Eᵣ lifts the exact trace, and native uniqueness and
persistence give Dʳ=Dˢ∩Hʳ.

Registered identity. J_a=DU(a)=L_u⁻¹E,   tr∘J_a=id,   J_a:S ≅ g_a=J_a(S).

Proof status in the dossier. Derived on the registered inputs. The all-order tower
reconstruction is spatial. Smooth dependence on the datum requires the registered compatible
inverse branches and persistence at all safe orders. Critical completion supplies a bounded
linear extension.

Dossier: endpoints/subspines/M5.2.md
-/

namespace AttackOnStokes.Bridges.M5_2

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  admitted : Set A
  smoothData : Set A
  chart : A → X
  graph : X → X
  heat : A → X
  smoothChart : Set A → Prop
  tangent : A → A → X
  derivative : A → A → X
  inverse : X → X → X
  trace : X → A

variable {A X : Type*} [TopologicalSpace A] (ctx : Context A X)

/-- The critical graph supplies open local solution coordinates. Inputs: mild_solution_unique. -/
def step1 : Prop :=
  IsOpen ctx.admitted ∧ ∀ a ∈ ctx.admitted, ctx.graph (ctx.chart a) = ctx.heat a

/-- The levelwise branches form one smooth Fréchet chart. Inputs: S1, smoothField_realization,
both_spaces_frechet. -/
def step2 : Prop :=
  ∀ a ∈ ctx.admitted ∩ ctx.smoothData, ∃ U : Set A, a ∈ U ∧ IsOpen U ∧ ctx.smoothChart (U ∩
    ctx.smoothData)

/-- The derivative identifies the smooth tangent fibre and extends critically. Inputs: S2,
mild_solution_initial. -/
def step3 : Prop :=
  ∀ a ∈ ctx.admitted, ∀ h, ctx.tangent a h = ctx.inverse (ctx.chart a) (ctx.heat h) ∧ ctx.derivative
    a h = ctx.tangent a h ∧ ctx.trace (ctx.tangent a h) = h

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M5_2

namespace AttackOnStokes.Bridges.M5_2

open SobolevChart FrechetTower Filter Set
open scoped Topology ContDiff Classical
noncomputable section

variable {A F X : ℕ → Type*} [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace ℝ (A j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
    [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)] [∀ j, CompleteSpace (X j)]

/-- Level zero is the critical Hilbert graph. Successive safe levels
represent the same physical datum and distributional trajectory under
these inclusions. Persistence identifies their admission domains. -/
structure Tower (A F X : ℕ → Type*) [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace ℝ (A j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
    [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)] where
  level : ∀ j, Level (A j) (F j) (X j)
  dataDown : ∀ j, A (j+1) →L[ℝ] A j
  pathDown : ∀ j, X (j+1) →L[ℝ] X j
  dataInjective : ∀ j, Function.Injective (dataDown j)
  pathInjective : ∀ j, Function.Injective (pathDown j)
  graphDown : ∀ j u, pathDown j ((level (j+1)).graph u) = (level j).graph (pathDown j u)
  heatDown : ∀ j a, pathDown j ((level (j+1)).heat a) = (level j).heat (dataDown j a)
  traceDown : ∀ j u, dataDown j ((level (j+1)).trace u) = (level j).trace (pathDown j u)
  persistence : ∀ j a, dataDown j a ∈ (level j).admitted → a ∈ (level (j+1)).admitted

namespace Tower
variable (p : Tower A F X)
abbrev Data := coherent p.dataDown
abbrev Path := coherent p.pathDown

def domain : Set p.Data := (ev p.dataDown 0) ⁻¹' (p.level 0).admitted
theorem openDomain : IsOpen p.domain := (p.level 0).openAdmitted.preimage (ev _ _).continuous

omit [∀ j, CompleteSpace (X j)] in
theorem levelAdmitted (a : p.Data) (ha : a ∈ p.domain) : ∀ j, a.1 j ∈ (p.level j).admitted := by
  intro j
  induction j with
  | zero => exact ha
  | succ j ih => apply p.persistence; rwa [a.2 j]

omit [∀ j, CompleteSpace (X j)] in
theorem commutes (a : p.Data) (ha : a ∈ p.domain) (j : ℕ) :
    p.pathDown j ((p.level (j+1)).sectionMap (a.1 (j+1))) = (p.level j).sectionMap (a.1 j) := by
  apply (p.level j).injective
  rw [← p.graphDown,(p.level (j+1)).hit (p.levelAdmitted a ha _),p.heatDown,a.2 j,(p.level j).hit (p.levelAdmitted a ha _)]

def chart (a : p.Data) : p.Path :=
  if ha : a ∈ p.domain then ⟨fun j => (p.level j).sectionMap (a.1 j), p.commutes a ha⟩ else 0

omit [∀ j, CompleteSpace (X j)] in
theorem chart_level (a : p.Data) (ha : a ∈ p.domain) (j : ℕ) :
    (p.chart a).1 j = (p.level j).sectionMap (a.1 j) := by simp [chart,ha]

def graph (u : p.Path) : p.Path :=
  ⟨fun j => (p.level j).graph (u.1 j),fun j => (p.graphDown _ _).trans (congrArg (p.level j).graph (u.2 j))⟩

private def liftMap {V W : ℕ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    (v : ∀ j, V (j+1) →L[ℝ] V j) (w : ∀ j, W (j+1) →L[ℝ] W j) (f : ∀ j, V j →L[ℝ] W j)
    (compatible : ∀ x : coherent v, ∀ j, w j (f (j+1) (x.1 (j+1))) = f j (x.1 j)) :
    coherent v →L[ℝ] coherent w :=
  ((ContinuousLinearMap.pi fun j => (f j).comp (ev v j)).codRestrict (coherent w) compatible)

def heat : p.Data →L[ℝ] p.Path := liftMap _ _ (fun j => (p.level j).heat)
  fun a j => (p.heatDown j _).trans (congrArg (p.level j).heat (a.2 j))

def trace : p.Path →L[ℝ] p.Data := liftMap _ _ (fun j => (p.level j).trace)
  fun a j => (p.traceDown j _).trans (congrArg (p.level j).trace (a.2 j))

omit [∀ j, CompleteSpace (X j)] in
theorem derivativeDown (u : p.Path) (j : ℕ) (v : X (j+1)) :
    p.pathDown j ((p.level (j+1)).L (u.1 (j+1)) v) = (p.level j).L (u.1 j) (p.pathDown j v) := by
  have h := (p.pathDown j).hasFDerivAt.comp (u.1 (j+1)) ((p.level (j+1)).derivGraph _)
  have h' := ((p.level j).derivGraph (p.pathDown j (u.1 (j+1)))).comp _ (p.pathDown j).hasFDerivAt
  have he : p.pathDown j ∘ (p.level (j+1)).graph = (p.level j).graph ∘ p.pathDown j := funext (p.graphDown j)
  rw [he] at h
  have hv := congrArg (fun f : X (j+1) →L[ℝ] X j => f v) (h.unique h')
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,u.2 j] using hv

def inverse (u : p.Path) : p.Path →L[ℝ] p.Path := liftMap _ _
  (fun j => ((p.level j).L (u.1 j)).symm.toContinuousLinearMap) (fun x j => by
    apply ((p.level j).L (u.1 j)).injective
    rw [← p.derivativeDown]
    change p.pathDown j (((p.level (j+1)).L _) (((p.level (j+1)).L _).symm _)) =
      (p.level j).L _ (((p.level j).L _).symm _)
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,x.2 j])

def tangent (a : p.Data) : p.Data →L[ℝ] p.Path := (p.inverse (p.chart a)).comp p.heat

omit [∀ j, CompleteSpace (X j)] in
theorem tangent_level (a : p.Data) (ha : a ∈ p.domain) (h : p.Data) (j : ℕ) :
    (p.tangent a h).1 j = (p.level j).response (a.1 j) (h.1 j) := by
  change ((p.level j).L ((p.chart a).1 j)).symm ((p.level j).heat (h.1 j)) = _
  rw [p.chart_level a ha j]; rfl

omit [∀ j, CompleteSpace (X j)] in
theorem trace_tangent (a : p.Data) (ha : a ∈ p.domain) (h : p.Data) : p.trace (p.tangent a h) = h := by
  apply Subtype.ext; funext j
  change (p.level j).trace ((p.tangent a h).1 j) = _
  rw [p.tangent_level a ha h j,(p.level j).trace_response]

theorem smoothOnDomain : BastianiOn p.chart p.domain := bastianiOfLevels _ _ _ _ p.openDomain
  (fun j => (p.level j).sectionMap) p.chart_level (fun a ha j => ((p.level j).localSection (p.levelAdmitted a ha j)).2.1)

/-- The derivative limit exists in the full Fréchet topology, and its
level zero component is the bounded extension on the critical Hilbert data. -/
theorem derivative (a : p.Data) (ha : a ∈ p.domain) (h : p.Data) :
    Tendsto (fun t : ℝ => t⁻¹ • (p.chart (a+t • h)-p.chart a)) (𝓝[≠] 0) (𝓝 (p.tangent a h)) := by
  have stay : ∀ᶠ t : ℝ in 𝓝[≠] 0, a+t • h ∈ p.domain := by
    have hc : Continuous (fun t : ℝ => a+t • h) := by fun_prop
    exact (hc.continuousAt.eventually (p.openDomain.mem_nhds (by simpa using ha))).filter_mono nhdsWithin_le_nhds
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr; intro j
  have der := ((p.level j).localSection (p.levelAdmitted a ha j)).2.2.hasLineDerivAt (h.1 j)
  rw [p.tangent_level a ha h j]
  apply der.tendsto_slope_zero.congr'
  filter_upwards [stay] with t ht
  change _ = t⁻¹ • ((p.chart (a+t • h)).1 j - (p.chart a).1 j)
  rw [p.chart_level _ ht,p.chart_level _ ha]; rfl

/-- The actual directional derivative selected by the punctured scalar limit. -/
def directional (a h : p.Data) := limUnder (𝓝[≠] (0 : ℝ)) (fun t => t⁻¹ • (p.chart (a+t • h)-p.chart a))

def nativeContext : Context p.Data p.Path where
  admitted := p.domain
  smoothData := univ
  chart := p.chart
  graph := p.graph
  heat := p.heat
  smoothChart := BastianiOn p.chart
  tangent a h := p.tangent a h
  derivative := p.directional
  inverse u v := p.inverse u v
  trace := p.trace

omit [∀ j, CompleteSpace (X j)] in
theorem criticalEmbedding : Function.Injective (ev p.dataDown 0) ∧ Function.Injective (ev p.pathDown 0) := by
  constructor
  · intro a b he; apply Subtype.ext; funext j
    induction j with
    | zero => exact he
    | succ j ih => apply p.dataInjective j; rwa [a.2 j,b.2 j]
  · intro a b he; apply Subtype.ext; funext j
    induction j with
    | zero => exact he
    | succ j ih => apply p.pathInjective j; rwa [a.2 j,b.2 j]

/-- The smooth tangent fibre is the actual range of the lifted
differential. Its inverse is restriction of the physical trace. -/
def tangentEquiv (a : p.Data) (ha : a ∈ p.domain) : p.Data ≃L[ℝ] (p.tangent a).range where
  toFun h := ⟨p.tangent a h,⟨h,rfl⟩⟩
  invFun v := p.trace v.1
  left_inv := p.trace_tangent a ha
  right_inv v := by
    obtain ⟨h,hh⟩ := v.property
    apply Subtype.ext
    change p.tangent a (p.trace v.1) = v.1
    rw [← hh]; exact congrArg (p.tangent a) (p.trace_tangent a ha h)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  continuous_toFun := (p.tangent a).continuous.subtype_mk _
  continuous_invFun := p.trace.continuous.comp continuous_subtype_val

theorem smoothAtlas :
    conclusion p.nativeContext ∧
      ∀ (a : p.Data) (ha : a ∈ p.domain),
        (∀ h : p.Data, (p.tangentEquiv a ha h).1 = p.tangent a h) ∧
        ∃ extension : A 0 →L[ℝ] X 0, extension = (p.level 0).response (a.1 0) ∧
          ∀ h : p.Data, extension (h.1 0) = (p.tangent a h).1 0 := by
  constructor
  · refine ⟨⟨p.openDomain,?_⟩,?_,?_⟩
    · intro a ha; apply Subtype.ext; funext j
      change (p.level j).graph ((p.chart a).1 j) = (p.level j).heat (a.1 j)
      rw [p.chart_level _ ha]; exact (p.level j).hit (p.levelAdmitted a ha _)
    · intro a ha; refine ⟨p.domain,ha.1,p.openDomain,?_⟩
      change BastianiOn p.chart (p.domain ∩ univ)
      rw [inter_univ]; exact p.smoothOnDomain
    · intro a ha h
      exact ⟨rfl,(p.derivative a ha h).limUnder_eq,p.trace_tangent a ha h⟩
  · intro a ha
    exact ⟨fun _ => rfl,(p.level 0).response (a.1 0),rfl,fun h => (p.tangent_level a ha h 0).symm⟩

end Tower
end
end AttackOnStokes.Bridges.M5_2

#print axioms AttackOnStokes.Bridges.M5_2.Tower.smoothAtlas
