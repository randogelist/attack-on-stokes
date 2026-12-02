import Spine.Bridges.EH02
import Spine.Bridges.EH03

/-! # EH04 · GGH_EHRENFEST_INFINITE_FLUX_OBSTRUCTION

Scope. At an actual finite accessible endpoint, EH03 and bounded-layer closure give q=q_W→0.
Orient τ toward the endpoint. Use q locally absolutely continuous and positive, and the
prescribed tower weight φ with a positive charge c_j on each band [1/b_(j+1),1/b_j], ∑c_j=∞.

Registered identity. ∫ₐᵇ−⟨ψ,[W,K]ψ⟩/φ(q_W) dτ = Θ(q_W(b))−Θ(q_W(a)); the oriented improper
integral diverges at an accessible endpoint.

Proof status in the dossier. Derived on the registered inputs. The scalar log identity is
reusable. The piecewise Osgood observable and its a.e. chain rule are on log amplitude. A
physical-time reciprocal-threshold or stopped-drift theorem proves a different implication.

Dossier: endpoints/subspines/EH04.md
-/

namespace AttackOnStokes.Bridges.EH04

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context where
  arc : Set ℝ
  charge : ℝ → ℝ
  primitive : ℝ → ℝ
  weight : ℝ → ℝ
  commutator : ℝ → ℝ
  approach : Filter ℝ
  base : ℝ

variable (ctx : Context)

/-- Construct a primitive with a divergent charge at zero. Inputs: log_radius_hasDerivAt. -/
def step1 : Prop :=
  Filter.Tendsto ctx.primitive (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop

/-- Integrate the signed observable flux on a compact admitted segment. Inputs: S1,
log_radius_hasDerivAt. -/
def step2 : Prop :=
  ∀ a b, Set.uIcc a b ⊆ ctx.arc → (∫ t in a..b, -ctx.commutator t / ctx.weight (ctx.charge t)) =
    ctx.primitive (ctx.charge b) - ctx.primitive (ctx.charge a)

/-- Pass to the oriented endpoint. Inputs: S2. -/
def step3 : Prop :=
  Filter.Tendsto (fun b => ∫ t in ctx.base..b, -ctx.commutator t / ctx.weight (ctx.charge t))
    ctx.approach Filter.atTop

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step2 ctx ∧ Filter.Tendsto (fun b => ∫ t in ctx.base..b, -ctx.commutator t / ctx.weight
    (ctx.charge t)) ctx.approach Filter.atTop

end

end AttackOnStokes.Bridges.EH04
