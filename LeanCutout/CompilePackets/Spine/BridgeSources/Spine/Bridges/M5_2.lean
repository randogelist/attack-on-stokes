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
