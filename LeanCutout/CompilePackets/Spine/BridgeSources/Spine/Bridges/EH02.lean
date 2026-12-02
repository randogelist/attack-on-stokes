import Mathlib.Analysis.InnerProductSpace.Calculus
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

open scoped InnerProductSpace in
/-- Differentiate a fixed bounded observable along the EH01 normalized
radial evolution. The covariance subtracts exactly the radial component. -/
theorem ofNormalizedEvolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (arc : Set ℝ) (ψ : ℝ → H) (W : H →L[ℝ] H) (selfAdj : W.adjoint = W)
    (K G : ℝ → H →L[ℝ] H)
    (skew : ∀ t ∈ arc, (K t).adjoint = -(K t))
    (evolution : ∀ t ∈ arc, HasDerivAt ψ (K t (ψ t)) t)
    (centered : ∀ t ∈ arc, K t (ψ t) = G t (ψ t) - ⟪ψ t, G t (ψ t)⟫_ℝ • ψ t) :
    conclusion (⟨arc, ψ, W, fun t => K t, fun t => G t⟩ : Context H) := by
  intro t ht
  let x := ψ t
  let v := K t x
  have der := (evolution t ht).inner ℝ (W.hasFDerivAt.comp_hasDerivAt t (evolution t ht))
  have neg : ⟪v, W x⟫_ℝ = -⟪x, K t (W x)⟫_ℝ := by
    rw [← (K t).adjoint_inner_right x (W x), skew t ht]
    simp
  have jac : ⟪x, W v - K t (W x)⟫_ℝ = ⟪x, W v⟫_ℝ + ⟪v, W x⟫_ℝ := by
    rw [inner_sub_right, neg, sub_eq_add_neg]
  refine ⟨rfl, ?_, ?_⟩
  · rw [show (⟪ψ t, W (K t (ψ t)) - K t (W (ψ t))⟫_ℝ) = _ from jac]
    exact der
  · change ⟪x, W v - K t (W x)⟫_ℝ = 2 * ⟪W x - ⟪x, W x⟫_ℝ • x, G t x⟫_ℝ
    have swap : ⟪x, W v⟫_ℝ = ⟪W x, v⟫_ℝ := by
      convert W.adjoint_inner_right x v using 1
      rw [selfAdj]
    have derivative : v = G t x - ⟪x, G t x⟫_ℝ • x := centered t ht
    calc
      _ = 2 * ⟪W x, v⟫_ℝ := by rw [jac, swap]; linarith only [real_inner_comm v (W x)]
      _ = _ := by
        rw [derivative]
        simp only [inner_sub_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left]
        rw [real_inner_comm x (W x)]
        ring

end

end AttackOnStokes.Bridges.EH02
