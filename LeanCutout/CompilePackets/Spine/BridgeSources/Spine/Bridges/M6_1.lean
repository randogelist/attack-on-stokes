import Spine.Bridges.M4_1
import Spine.Bridges.M4_5

/-! # M6.1 · GGH_SMOOTH_REFERENCE_HILBERT_DENSITY

Scope. At fixed T assume the physical Stokes map L is an onto isometry from X_T to the weighted
datum/forcing sum H_c ⊕ Y_T. Smooth solenoidal data S and smooth compatible forces C are dense
in their respective factors. Assume L⁻¹(S × C) consists of allowed smooth reference paths, with
the indicated traces.

Registered identity. closure_X(X_T^∞)=X_T; closure_X(E(S))=ran E=ker(I−E tr).

Proof status in the dossier. Derived on the registered inputs. The periodic coefficient cutoff
supplies one input. The forcing core, preservation of smooth solenoidal data by L⁻¹, and the
graph isometry need their claimed physical domains.

Dossier: endpoints/subspines/M6.1.md
-/

namespace AttackOnStokes.Bridges.M6_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  smoothData : Set A
  smoothRefs : Set X
  heat : A → X
  trace : X → A

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] (ctx : Context A X)

/-- Smooth Stokes references are dense in the full finite-horizon graph X_T. Inputs:
criticalSobolevCutoff_tendsto. -/
def step1 : Prop :=
  Dense ctx.smoothRefs

/-- The pure-heat image is a closed subspace, and its smooth part is dense in that subspace. Inputs:
IsClosed.preimage_of_continuous, criticalSobolevCutoff_tendsto. -/
def step2 : Prop :=
  closure (ctx.heat '' ctx.smoothData) = Set.range ctx.heat ∧ Set.range ctx.heat = {u | ctx.heat
    (ctx.trace u) = u}

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  Dense ctx.smoothRefs ∧ step2 ctx

end

end AttackOnStokes.Bridges.M6_1
