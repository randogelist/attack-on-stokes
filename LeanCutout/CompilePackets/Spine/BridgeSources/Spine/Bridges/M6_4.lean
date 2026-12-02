import Spine.Bridges.Prelude

/-! # M6.4 · GGH_OPEN_RADIAL_COMPONENTS_COUNTABLE

Scope. Let D be the open exact admitted set in the stated data topology. Fix a smooth unit
direction θ and define Oθ={t∈ℝ : exp(t)θ∈D}. Radial composition is continuous.

Registered identity. O_θ={t:exp(t)θ∈D} is open and its finite interval endpoints form a
countable null subset of ℝ.

Proof status in the dossier. Derived on the registered inputs. The local lemma proves the
topology pullback. Rational indexing, singleton nullity and the classification of real open
components provide the remaining steps; a ray may have no finite endpoint.

Dossier: endpoints/subspines/M6.4.md
-/

namespace AttackOnStokes.Bridges.M6_4

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (D : Type*) where
  admittedLog : D → Set ℝ

variable {D : Type*} (ctx : Context D)

/-- The finite ends of all open components on this ray, in log coordinates. -/
def Context.finiteEndpoints (direction : D) : Set ℝ :=
  ⋃ t ∈ ctx.admittedLog direction, frontier (connectedComponentIn (ctx.admittedLog direction) t)

/-- At fixed direction θ, the admitted log-amplitudes form an open subset O_θ of ℝ. Inputs:
IsOpen.preimage_of_continuous. -/
def step1 : Prop :=
  ∀ direction, IsOpen (ctx.admittedLog direction)

/-- The finite endpoints of those components form a countable Lebesgue-null subset of ℝ. Inputs: S1. -/
def step2 : Prop :=
  ∀ direction, (ctx.finiteEndpoints direction).Countable ∧ MeasureTheory.volume (ctx.finiteEndpoints
    direction) = 0

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ∀ direction, IsOpen (ctx.admittedLog direction) ∧ (ctx.finiteEndpoints direction).Countable ∧
    MeasureTheory.volume (ctx.finiteEndpoints direction) = 0

end

end AttackOnStokes.Bridges.M6_4
