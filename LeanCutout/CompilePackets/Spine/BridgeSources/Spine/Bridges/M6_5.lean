import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Spine.Bridges.M6_4

/-! # M6.5 · GGH_ACCESSIBLE_ENDPOINTS_BOREL

Scope. In a finite-dimensional linear section V, the set O={(θ,t): exp(t)θ∈D} is jointly open in
the product of its unit sphere and ℝ. For each q∈ℚ, work on the open direction set O_q where
(θ,q)∈O.

Registered identity. F_acc∩(V∖{0}) is the log-polar image of ⋃_{q∈ℚ}(graph_fin α_q ∪ graph_fin
β_q).

Proof status in the dossier. Derived on the registered inputs. The local source supplies
openness of pullbacks. The compact tube and rational graph construction concerns finite
endpoints of actual ray components in a finite-dimensional linear section.

Dossier: endpoints/subspines/M6.5.md
-/

namespace AttackOnStokes.Bridges.M6_5

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (D V : Type*) where
  anchor : ℚ → Set D
  leftEnd : ℚ → D → EReal
  rightEnd : ℚ → D → EReal
  polar : D × ℝ → V
  accessibleNonzero : Set V

variable {D V : Type*} [TopologicalSpace D] [MeasurableSpace D] [MeasurableSpace V] (ctx : Context D V)

/-- Only finite real endpoints on the rational anchor domain enter this graph. -/
def Context.finiteGraphs (q : ℚ) : Set (D × ℝ) :=
  {p | p.1 ∈ ctx.anchor q ∧ (ctx.leftEnd q p.1 = (p.2 : EReal) ∨ ctx.rightEnd q p.1 = (p.2 : EReal))}

/-- A rational anchor produces semicontinuous component endpoints. Inputs:
IsOpen.preimage_of_continuous. -/
def step1 : Prop :=
  ∀ q, UpperSemicontinuousOn (ctx.leftEnd q) (ctx.anchor q) ∧ LowerSemicontinuousOn (ctx.rightEnd q)
    (ctx.anchor q)

/-- The finite accessible-endpoint relation is Borel on the section. Inputs: S1. -/
def step2 : Prop :=
  (∀ q, MeasurableSet (ctx.finiteGraphs q)) ∧ MeasurableSet
    ctx.accessibleNonzero ∧ ctx.accessibleNonzero = ctx.polar '' (⋃ q : ℚ, ctx.finiteGraphs q)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx

open Set in
private theorem openComponentTest {D : Type*} [TopologicalSpace D] (O : Set (D × ℝ))
    (hO : IsOpen O) (q b : ℝ) :
    IsOpen {θ | b ∈ connectedComponentIn {r | (θ,r) ∈ O} q} := by
  apply isOpen_iff_mem_nhds.mpr
  intro θ hb
  let ray := {r : ℝ | (θ,r) ∈ O}
  have hq : q ∈ ray := connectedComponentIn_nonempty_iff.mp ⟨b,hb⟩
  have seg : uIcc q b ⊆ ray :=
    (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
      (mem_connectedComponentIn hq) hb).trans (connectedComponentIn_subset _ _)
  obtain ⟨U, V, hu, _, hθ, hv, huv⟩ :=
    generalized_tube_lemma (isCompact_singleton (X := D) (x := θ)) (isCompact_uIcc (a := q) (b := b)) hO
      (by rintro ⟨w,r⟩ ⟨hw,hr⟩; have e : w = θ := hw; subst w; exact seg hr)
  apply Filter.mem_of_superset (hu.mem_nhds (hθ (mem_singleton θ)))
  intro w hw
  change b ∈ connectedComponentIn {r : ℝ | (w,r) ∈ O} q
  have sub : uIcc q b ⊆ {r : ℝ | (w,r) ∈ O} := fun r hr => huv (show (w,r) ∈ U ×ˢ V from ⟨hw,hv hr⟩)
  exact isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc sub right_mem_uIcc

open Set in
noncomputable def endpointsOf (C : Set ℝ) : EReal × EReal :=
  (sInf ((fun x : ℝ => (x : EReal)) '' C), sSup ((fun x : ℝ => (x : EReal)) '' C))

open Set in
private theorem continuousEnds {D : Type*} [TopologicalSpace D] (O : Set (D × ℝ))
    (hO : IsOpen O) (q : ℝ) :
    let ends := fun θ => endpointsOf (connectedComponentIn {r | (θ,r) ∈ O} q)
    UpperSemicontinuous (fun θ => (ends θ).1) ∧ LowerSemicontinuous (fun θ => (ends θ).2) := by
  dsimp only
  constructor
  · intro θ c hc
    obtain ⟨_,⟨b,hb,rfl⟩,hlt⟩ := sInf_lt_iff.mp hc
    filter_upwards [(openComponentTest O hO q b).mem_nhds hb] with w hw
    exact sInf_lt_iff.mpr ⟨_,⟨b,hw,rfl⟩,hlt⟩
  · intro θ c hc
    obtain ⟨_,⟨b,hb,rfl⟩,hlt⟩ := lt_sSup_iff.mp hc
    filter_upwards [(openComponentTest O hO q b).mem_nhds hb] with w hw
    exact lt_sSup_iff.mpr ⟨_,⟨b,hw,rfl⟩,hlt⟩
open Set in
def finiteEndRelation {D : Type*} (O : Set (D × ℝ)) : Set (D × ℝ) :=
  {p | ∃ b : ℝ, (p.1,b) ∈ O ∧
    let ends := endpointsOf (connectedComponentIn {r | (p.1,r) ∈ O} b)
    ends.1 = (p.2 : EReal) ∨ ends.2 = (p.2 : EReal)}

open Set in
noncomputable def componentContext {D V : Type*} (O : Set (D × ℝ)) (polar : D × ℝ → V) :
    Context D V where
  anchor q := {θ | (θ,(q:ℝ)) ∈ O}
  leftEnd q θ := (endpointsOf (connectedComponentIn {r | (θ,r) ∈ O} (q : ℝ))).1
  rightEnd q θ := (endpointsOf (connectedComponentIn {r | (θ,r) ∈ O} (q : ℝ))).2
  polar := polar
  accessibleNonzero := polar '' finiteEndRelation O

open Set in
theorem ofOpenLogRelation {D V : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    [MeasurableSpace V] (O : Set (D × ℝ)) (hO : IsOpen O)
    (polar : D × ℝ → V) (embedding : MeasurableEmbedding polar) :
    conclusion (componentContext O polar) := by
  let c := componentContext O polar
  have ends := continuousEnds O hO
  have anchor (q : ℚ) : MeasurableSet (c.anchor q) :=
    (hO.preimage (continuous_id.prodMk continuous_const)).measurableSet
  have graphs (q : ℚ) : MeasurableSet (c.finiteGraphs q) := by
    have hl : Measurable (fun p : D × ℝ => c.leftEnd q p.1) := (ends (q:ℝ)).1.measurable.comp measurable_fst
    have hr : Measurable (fun p : D × ℝ => c.rightEnd q p.1) := (ends (q:ℝ)).2.measurable.comp measurable_fst
    have height : Measurable (fun p : D × ℝ => (p.2 : EReal)) :=
      continuous_coe_real_ereal.measurable.comp measurable_snd
    exact ((anchor q).preimage measurable_fst).inter
      ((measurableSet_eq_fun hl height).union (measurableSet_eq_fun hr height))
  have same : finiteEndRelation O = ⋃ q : ℚ, c.finiteGraphs q := by
    ext p
    constructor
    · rintro ⟨b, hb, atEnd⟩
      let ray := {r : ℝ | (p.1,r) ∈ O}
      have ho : IsOpen ray := hO.preimage (continuous_const.prodMk continuous_id)
      obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open (ho.connectedComponentIn (x := b))
        ⟨b, mem_connectedComponentIn (show b ∈ ray from hb)⟩
      refine mem_iUnion.mpr ⟨q, connectedComponentIn_subset ray b hq, ?_⟩
      change ((endpointsOf (connectedComponentIn ray (q:ℝ))).1 = _ ∨
        (endpointsOf (connectedComponentIn ray (q:ℝ))).2 = _)
      rwa [← connectedComponentIn_eq hq]
    · intro hp
      obtain ⟨q,hq⟩ := mem_iUnion.mp hp
      exact ⟨q,hq.1,hq.2⟩
  refine ⟨fun q => ⟨(ends q).1.upperSemicontinuousOn _, (ends q).2.lowerSemicontinuousOn _⟩,
    graphs, ?_, ?_⟩
  · exact embedding.measurableSet_image.mpr (same ▸ MeasurableSet.iUnion graphs)
  · exact congrArg (polar '' ·) same

/-- Finite endpoints of the actual log-radius components in an open real section. -/
theorem ofOpenSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (U : Set E) (hU : IsOpen U) :
    let polar := fun p : Metric.sphere (0 : E) 1 × ℝ => Real.exp p.2 • p.1.val
    conclusion (componentContext (polar ⁻¹' U) polar) := by
  let e := ((Homeomorph.refl (Metric.sphere (0 : E) 1)).prodCongr
    Real.expOrderIso.toHomeomorph).trans (homeomorphUnitSphereProd E).symm
  let polar := fun p : Metric.sphere (0 : E) 1 × ℝ => Real.exp p.2 • p.1.val
  have heq : polar = Subtype.val ∘ e := by
    funext p
    simp [polar, e, Real.coe_expOrderIso_apply]
  apply ofOpenLogRelation
  · exact hU.preimage (Real.continuous_exp.comp continuous_snd |>.smul (continuous_subtype_val.comp continuous_fst))
  · change MeasurableEmbedding polar
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl).comp e.measurableEmbedding

end

end AttackOnStokes.Bridges.M6_5
