import Spine.Bridges.M4_5
import Spine.Bridges.M5_2

/-! # M6.2 · GGH_LOCAL_TANGENT_HILBERT_DENSITY

Scope. At an exact hit u assume the bounded native trace, tr E=I, tr Q(v,w)=0, and a bounded
two-sided inverse R_u for L_u=I−Q(u,·)−Q(·,u). S is dense in H_c.

Registered identity. closure_X(J_a(S))=J_a(H_c)=ker(I−J_a tr), with tr∘J_a=I.

Proof status in the dossier. Derived on the registered inputs. Requires M5.2 to identify the
physical solution-chart derivative and its bounded inverse on the exact hit; the trajectory
primitive supplies only the trace-coordinate input.

Dossier: endpoints/subspines/M6.2.md
-/

namespace AttackOnStokes.Bridges.M6_2

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  smoothData : Set A
  tangent : A → X
  trace : X → A

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] (ctx : Context A X)

/-- The tangent lift J_a=R_u E has continuous left inverse tr. Inputs:
criticalTracePrimitiveCoeff_initial. -/
def step1 : Prop :=
  Continuous ctx.trace ∧ ∀ h, ctx.trace (ctx.tangent h) = h

/-- The closure of the smooth tangent image is exactly the critical tangent image. Inputs: S1,
IsClosed.preimage_of_continuous, criticalSobolevCutoff_tendsto. -/
def step2 : Prop :=
  closure (ctx.tangent '' ctx.smoothData) = Set.range ctx.tangent ∧ Set.range ctx.tangent = {u |
    ctx.tangent (ctx.trace u) = u}

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (∀ h, ctx.trace (ctx.tangent h) = h) ∧ step2 ctx

end

end AttackOnStokes.Bridges.M6_2
