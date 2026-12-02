import Spine.Bridges.EH01

/-! # EH02 · GGH_EHRENFEST_EXPECTATION_IDENTITY

Scope. Use EH01 on an admitted radial interval, take W fixed bounded self-adjoint in the graph
metric and set q=⟨ψ,Wψ⟩. The two sources exhibit inner-product differentiation and a separately
scoped pointwise transport commutator.

Registered identity. q_W′=⟨ψ,[W,K]ψ⟩=2⟨(W−q_W I)ψ,Gψ⟩.

Proof status in the dossier. Derived on the registered inputs. This differentiates a fixed
bounded self-adjoint observable in the native graph metric along log amplitude. A physical-time
stopped scalar has a different observable, parameter and drift.

Dossier: endpoints/subspines/EH02.md
-/

namespace AttackOnStokes.Bridges.EH02

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X : Type*) where
  arc : Set ℝ
  psi : ℝ → X
  observable : X → X
  generator : ℝ → X → X
  response : ℝ → X → X

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (ctx : Context X)

/-- Expectation of the same normalized trajectory and observable used in the flux. -/
def Context.charge (t : ℝ) : ℝ := ⟪ctx.psi t, ctx.observable (ctx.psi t)⟫_ℝ

/-- Differentiate a bounded observable. Inputs: hasDerivAt_apply. -/
def step1 : Prop :=
  ∀ t ∈ ctx.arc, HasDerivAt ctx.charge (⟪ctx.psi t, ctx.observable (ctx.generator t (ctx.psi t)) -
    ctx.generator t (ctx.observable (ctx.psi t))⟫_ℝ) t

/-- Express the same derivative as a centered expectation. Inputs: S1. -/
def step2 : Prop :=
  ∀ t ∈ ctx.arc, ⟪ctx.psi t, ctx.observable (ctx.generator t (ctx.psi t)) - ctx.generator t
    (ctx.observable (ctx.psi t))⟫_ℝ = 2 * ⟪ctx.observable (ctx.psi t) - ctx.charge t • ctx.psi t,
    ctx.response t (ctx.psi t)⟫_ℝ

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ∀ t ∈ ctx.arc, ctx.charge t = ⟪ctx.psi t, ctx.observable (ctx.psi t)⟫_ℝ ∧ HasDerivAt ctx.charge
    (⟪ctx.psi t, ctx.observable (ctx.generator t (ctx.psi t)) - ctx.generator t (ctx.observable
    (ctx.psi t))⟫_ℝ) t ∧ ⟪ctx.psi t, ctx.observable (ctx.generator t (ctx.psi t)) - ctx.generator t
    (ctx.observable (ctx.psi t))⟫_ℝ = 2 * ⟪ctx.observable (ctx.psi t) - ctx.charge t • ctx.psi t,
    ctx.response t (ctx.psi t)⟫_ℝ

theorem ofFluxIdentities (hd : step1 ctx) (hc : step2 ctx) : conclusion ctx := by
  intro t ht
  exact ⟨rfl, hd t ht, hc t ht⟩

end

end AttackOnStokes.Bridges.EH02
