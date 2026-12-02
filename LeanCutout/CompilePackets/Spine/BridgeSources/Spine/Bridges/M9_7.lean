import Spine.Bridges.M9_1
import Spine.Bridges.M9_4

/-! # M9.7 · FDSN_PREFIX_SINGULAR_FAMILIES

Scope. Fix an admitted seed and a preterminal restart 0<s<T*. Let h be a nonzero smooth
solenoidal field supported in a compact subinterval of (0,s), with spatial localization or decay
as the domain requires.

Registered identity. uλ=u+λh, fλ=f+λ(hₜ−νΔh+B(u,h)+B(h,u))+λ²B(h,h), with (uλ,fλ)=(u,f) on the
tail; compact nonzero smooth h gives fλ≠fμ for λ≠μ.

Proof status in the dossier. Derived on the registered inputs. This family requires a supplied
compatible seed. The source phase families are special cases of compensated-force constructions,
with their own supports and parameters; they do not prove this arbitrary-prefix or
all-dimensional theorem. Broader competitor exclusion requires a justified uniqueness argument.

Dossier: endpoints/subspines/M9.7.md
-/

namespace AttackOnStokes.Bridges.M9_7

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X : Type*) where
  base : X
  correction : X
  baseForce : X
  linearTerm : X
  quadraticTerm : X
  velocity : ℝ → X
  force : ℝ → X
  tail : X → X
  trace : X → X
  admissible : X → Prop
  finiteEnergy : X → Prop
  compactNonzero : X → Prop

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (ctx : Context X)

/-- An arbitrary real parameter changes the prefix while preserving the tail and initial state.
Inputs: residualForce, tsupport_residualForce_sub_subset, cofinalVelocityBlowup_of_late_eq. -/
def step1 : Prop :=
  ∀ r, ctx.velocity r = ctx.base + r • ctx.correction ∧ ctx.force r = ctx.baseForce + r •
    ctx.linearTerm + r ^ 2 • ctx.quadraticTerm ∧ ctx.tail (ctx.velocity r) = ctx.tail ctx.base ∧
    ctx.tail (ctx.force r) = ctx.tail ctx.baseForce ∧ ctx.trace (ctx.velocity r) = ctx.trace
    ctx.base

/-- The family is injective by velocity and admits distinct forces for compact smooth prefixes.
Inputs: S1, residualForce, gronwall_zero, localizedPairForce_projectedSeparation. -/
def step2 : Prop :=
  ctx.compactNonzero ctx.correction → Function.Injective ctx.velocity ∧ Function.Injective ctx.force

/-- The receiving admissibility and finite energy persist for each parameter. Inputs: S1,
admissiblePeriodicForce_residual, localizedPair_exactRealization, FDSN_R3. -/
def step3 : Prop :=
  ∀ r, ctx.admissible (ctx.force r) ∧ ctx.finiteEnergy (ctx.velocity r)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (∀ r, ctx.velocity r = ctx.base + r • ctx.correction ∧ ctx.force r = ctx.baseForce + r •
    ctx.linearTerm + r ^ 2 • ctx.quadraticTerm ∧ ctx.tail (ctx.velocity r) = ctx.tail ctx.base ∧
    ctx.tail (ctx.force r) = ctx.tail ctx.baseForce) ∧ (ctx.compactNonzero ctx.correction →
    Function.Injective ctx.force)

end

end AttackOnStokes.Bridges.M9_7
