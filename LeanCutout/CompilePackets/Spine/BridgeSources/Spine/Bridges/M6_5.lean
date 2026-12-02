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

end

end AttackOnStokes.Bridges.M6_5
