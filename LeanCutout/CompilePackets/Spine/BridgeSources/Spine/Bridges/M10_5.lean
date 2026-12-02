import Spine.Bridges.M9_7
import Spine.Bridges.M10_4

/-! # M10.5 · FORCED_FDSN_TERMINAL_HERGLOTZ_INVARIANCE

Scope. A seed and its prefix perturbation have identical velocity and force on [s,T), where
0≤s<T<∞. Use the same ν, native operator J, clock origin s and complexification of H.

Registered identity. Identical restarted tails imply Πₛᵘ=Πₛᵘʰ. For divergent action on 0≤s<T<∞,
limₘ(∫tᵐ dTr Πₛ)^{1/m}=T.

Proof status in the dossier. Derived on the registered inputs. Periodic tail equality has native
source. The transformed scalar kernel, the operator-valued measure and the terminal lower bound
use the indicated changes of variable and M10.4. Earlier restarts require their own tail
equality.

Dossier: endpoints/subspines/M10.5.md
-/

namespace AttackOnStokes.Bridges.M10_5

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X M H : Type*) where
  start : ℝ
  terminal : ℝ
  tail : X → X
  mass : X → M
  transform : M → ℂ → H
  moment : M → ℕ → ℝ
  divergent : X → Prop

variable {X M H : Type*} (ctx : Context X M H)

/-- A perturbation ending before restart s preserves the entire restarted measure. Inputs:
localizedPairVelocity_eq_seed_off_support, localizedPairForceCorrection_tsupport_subset. -/
def step1 : Prop :=
  ∀ u v, ctx.tail u = ctx.tail v → ctx.mass u = ctx.mass v

/-- The common measure has the same operator Herglotz transform and moments. Inputs: S1,
resolvent_eq_integral_positiveKernel, analyticAt_resolvent. -/
def step2 : Prop :=
  ∀ u v, ctx.tail u = ctx.tail v → (∀ z, ctx.transform (ctx.mass u) z = ctx.transform (ctx.mass v)
    z) ∧ ∀ m, ctx.moment (ctx.mass u) m = ctx.moment (ctx.mass v) m

/-- Divergent action at a finite T is visible in the scalar moment roots. Inputs: transform_zero. -/
def step3 : Prop :=
  ∀ u, 0 ≤ ctx.start → ctx.start < ctx.terminal → ctx.divergent u → Filter.Tendsto (fun m : ℕ =>
    (ctx.moment (ctx.mass u) m) ^ ((m : ℝ)⁻¹)) Filter.atTop (nhds ctx.terminal)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ ∀ u, 0 ≤ ctx.start → ctx.start < ctx.terminal → ctx.divergent u → Filter.Tendsto (fun
    m : ℕ => (ctx.moment (ctx.mass u) m) ^ ((m : ℝ)⁻¹)) Filter.atTop (nhds ctx.terminal)

end

end AttackOnStokes.Bridges.M10_5
