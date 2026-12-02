import Spine.Bridges.M4_2
import Spine.Bridges.M4_3
import Spine.Bridges.M4_5

/-! # M3.1 · GGH_EXACT_GRAPH_REGULARITY

Scope. M4.1 identifies Stokes coordinates S_Tu=(tr u,u_t+νAu). M4.2 gives the native signed
Duhamel product and invertible L_z on the graph. Use actual translation-equivariant operators
and native interval restriction. D≥2, s=d/2−1.

Registered identity. F_T(u)=E_Ta ⇒ tr(u)=a,   ∂ₜu+νAu+P div(u⊗u)=0;   F_T(u)=F_T(v) ⇒ u=v in
X_T.

Proof status in the dossier. Derived on the registered inputs. Requires an actual hit, the
native two-sided critical response and the stated trace, restart, product and translation
properties. The local periodic and smooth-order results support their specified regularity
classes. Existence for arbitrary data is a separate premise.

Dossier: endpoints/subspines/M3.1.md
-/

namespace AttackOnStokes.Bridges.M3_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  graph : X → X
  heat : A → X
  trace : X → A
  projectedNSE : X → Prop
  smoothClosed : X → Prop
  smoothPositive : X → Prop
  smoothData : A → Prop

variable {A X : Type*} (ctx : Context A X)

/-- An exact graph hit has trace a and solves the projected NSE. Inputs:
inhomogeneous_heat_value_hasDerivAt, LocalSobolevFlow.physical_equation,
LocalSobolevFlow.initial_eq. -/
def step1 : Prop :=
  ∀ u a, ctx.graph u = ctx.heat a → ctx.trace u = a ∧ ctx.projectedNSE u

/-- The same-datum graph hit is unique. Inputs: initial_classical_front_unique. -/
def step2 : Prop :=
  Function.Injective ctx.graph

/-- Smooth spatial data give all required spatial and temporal derivatives. Inputs: S1,
LocalSobolevFlow.velocity_spacetime_smooth, smoothField_realization. -/
def step3 : Prop :=
  ∀ u a, ctx.graph u = ctx.heat a → ctx.smoothData a → ctx.smoothClosed u

/-- Rough graph data smooth at positive times for the same trajectory. Inputs: S3,
CRITICAL_POSITIVE_SCALE_TIME_SMOOTH. -/
def step4 : Prop :=
  ∀ u a, ctx.graph u = ctx.heat a → ctx.smoothPositive u

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (∀ u a, ctx.graph u = ctx.heat a → ctx.trace u = a ∧ ctx.projectedNSE u ∧ ctx.smoothPositive u ∧
    (ctx.smoothData a → ctx.smoothClosed u)) ∧ Function.Injective ctx.graph

end

end AttackOnStokes.Bridges.M3_1
