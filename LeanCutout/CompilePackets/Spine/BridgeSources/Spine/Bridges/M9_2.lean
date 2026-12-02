import Spine.Bridges.M9_1

/-! # M9.2 · FDSN_ADDITIVE_ACTION_AND_FIBRES

Scope. Fix p, ν and the initial trace. Let the permitted corrections form an additive space of
smooth zero-trace divergence-free fields. Record any support constraints on that space.

Registered identity. Tₖ∘Tₕ=Tₕ₊ₖ, T₀=Id, Tₕ⁻¹=T₋ₕ; fixed-pressure, fixed-residual states share an
orbit iff v−u is permitted.

Proof status in the dossier. Derived on the registered inputs. Freeness and transitivity on the
unrestricted compatible fibre follow algebraically. Neither the source definition nor this
argument identifies every orbit for a support-restricted subgroup or a fixed-force equation.

Dossier: endpoints/subspines/M9.2.md
-/

namespace AttackOnStokes.Bridges.M9_2

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X P : Type*) where
  increment : X → X → X
  permitted : X → Prop
  residual : X → P → X → X

variable {X P : Type*} [AddCommGroup X] (ctx : Context X P)

/-- The residual increments form an additive cocycle. Inputs: residualForce,
residualForce_zero_correction. -/
def step1 : Prop :=
  ∀ u h k, ctx.increment u (h + k) = ctx.increment u h + ctx.increment (u + h) k ∧ ctx.increment u 0
    = 0

/-- An orbit is exactly a fibre subject to the correction constraint. Inputs: S1. -/
def step2 : Prop :=
  ∀ u v p f g, (∃ h, ctx.permitted h ∧ v = u + h ∧ g = f + ctx.increment u h) ↔ ctx.residual v p g =
    ctx.residual u p f ∧ ctx.permitted (v - u)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (∀ u h k, ctx.increment u (h + k) = ctx.increment u h + ctx.increment (u + h) k) ∧ ∀ u v p f g, (∃
    h, ctx.permitted h ∧ v = u + h ∧ g = f + ctx.increment u h) ↔ ctx.residual v p g = ctx.residual
    u p f ∧ ctx.permitted (v - u)

end

end AttackOnStokes.Bridges.M9_2
