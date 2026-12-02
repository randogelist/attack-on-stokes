import Spine.Bridges.M10_1

/-! # M10.3 · FORCED_UNIT_COMPENSATION_IDENTITY

Scope. ρ=λ₊ is locally integrable on [s,T), σ=(−λ)₊. The weighted velocity identity uses the
exact M10.1 balance and absolutely continuous scalar energy.

Registered identity. qₛ(t)+∫ₛᵗqₛρ=1. For v=qₛ^{1/4}u,
(‖v‖²_H)′+ν‖v‖²_V+σ‖v‖²_H/2=2qₛ^{1/4}Re⟨f,v⟩.

Proof status in the dossier. Derived on the registered inputs. The scalar identity follows for
every nonnegative locally integrable rate. The weighted identity uses an absolutely continuous
physical energy satisfying M10.1.

Dossier: endpoints/subspines/M10.3.md
-/

namespace AttackOnStokes.Bridges.M10_3

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context where
  nu : ℝ
  start : ℝ
  terminal : ℝ
  clock : ℝ → ℝ
  positiveRate : ℝ → ℝ
  negativeRate : ℝ → ℝ
  weightedEnergy : ℝ → ℝ
  weightedDt : ℝ → ℝ
  weightedDiss : ℝ → ℝ
  weightedPairing : ℝ → ℝ

variable (ctx : Context)

/-- Every restart carries an exact scalar unit balance. Inputs: caloric_primitive_hasDerivAt. -/
def step1 : Prop :=
  ∀ t ∈ Set.Ico ctx.start ctx.terminal, ctx.clock t + (∫ r in ctx.start..t, ctx.clock r *
    ctx.positiveRate r) = 1

/-- The quarter-power rescaling cancels the positive rate in the physical energy. Inputs: S1,
complex_normSq_hasDerivAt. -/
def step2 : Prop :=
  ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo ctx.start ctx.terminal), ctx.weightedDt t + ctx.nu *
    ctx.weightedDiss t + ctx.negativeRate t * ctx.weightedEnergy t / 2 = 2 * (ctx.clock t ^ (1 / 4 :
    ℝ)) * ctx.weightedPairing t

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx

end

end AttackOnStokes.Bridges.M10_3
