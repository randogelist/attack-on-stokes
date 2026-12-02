import Spine.Bridges.M10_1
import Spine.Bridges.M4_3

/-! # M10.2 · FORCED_INTRINSIC_ACTION_CONTINUATION

Scope. M10.1 holds up to finite T. ∫ₛᵀρ<∞ and f∈L²(s,T;V′). For continuation assume a native
forced local theory at the same regularity with forcing extending beyond T and compatible
low-frequency control.

Registered identity. ∫ₛᵀρ<∞ and f∈L²V′ imply supₛ≤ₜ<T Y(t)+∫ₛᵀZ<∞. With a matching forced
restart, a finite singular endpoint implies ∫ₛᵀρ=∞.

Proof status in the dossier. Derived on the registered inputs. Same-class forced local
existence, uniqueness, trace compatibility and the continuation of the force are the remaining
physical hypotheses.

Dossier: endpoints/subspines/M10.2.md
-/

namespace AttackOnStokes.Bridges.M10_2

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  start : ℝ
  terminal : ℝ
  action : ℝ≥0∞
  forceSq : ℝ≥0∞
  diss : ℝ≥0∞
  energy : ℝ → ℝ≥0∞
  finiteGraph : X → Prop
  solution : X
  traceAt : X → ℝ → A
  matchedForcedRestart : Prop
  singular : Prop

variable {A X : Type*} [TopologicalSpace A] (ctx : Context A X)

/-- Finite action controls both the energy supremum and total dissipation up to T. Inputs:
linear_dissipation_integrating_factor_antitone. -/
def step1 : Prop :=
  ctx.action < ⊤ → ctx.forceSq < ⊤ → (∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ Set.Ico ctx.start ctx.terminal,
    ctx.energy t ≤ M) ∧ ctx.diss < ⊤

/-- The same physical trajectory has finite critical graph norm and an endpoint trace. Inputs: S1,
criticalEnergy_interpolation, CRITICAL_HHALF_STRONG_TRACE_OF_INTEGRAL_EVOLUTION. -/
def step2 : Prop :=
  ctx.action < ⊤ → ctx.forceSq < ⊤ → ctx.finiteGraph ctx.solution ∧ ∃ a : A, Filter.Tendsto
    (ctx.traceAt ctx.solution) (nhdsWithin ctx.terminal (Set.Iio ctx.terminal)) (nhds a)

/-- A compatible forced restart contradicts a genuine finite singular endpoint. Inputs: S2,
maximal_classical_lifetime_eq_top_of_uniform_H1. -/
def step3 : Prop :=
  ctx.matchedForcedRestart → ctx.forceSq < ⊤ → ctx.singular → ctx.action = ⊤

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M10_2
