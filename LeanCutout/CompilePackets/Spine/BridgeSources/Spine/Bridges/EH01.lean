import Mathlib.Analysis.InnerProductSpace.Adjoint
import Spine.Bridges.M5_2

/-! # EH01 · GGH_NORMALIZED_EHRENFEST_GENERATOR

Scope. Fix physical horizon T. On an open admitted segment of a(τ)=exp(τ)θ, θ≠0, assume the
actual graph trajectory u is C¹ in τ, F(u)=Ea, F(u)=u−Q(u,u), Q symmetric, E linear and
Rᵤ=(DF(u))⁻¹ in the native real Hilbert space.

Registered identity. On one admitted log-amplitude chart, u′=u+R_uQ(u,u) and ψ′=Kψ, K*=−K.

Proof status in the dossier. Derived on the registered inputs. The strong-operator product rule
genuinely differentiates the two-input quadratic term. The native C¹ chart, inverse, real
Hilbert inner product and nonzero graph trace are inputs; τ is log amplitude at fixed physical
horizon.

Dossier: endpoints/subspines/EH01.md
-/

namespace AttackOnStokes.Bridges.EH01

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] where
  arc : Set ℝ
  path : ℝ → X
  normalized : ℝ → X
  velocity : ℝ → X
  quadratic : ℝ → X → X
  inverse : ℝ → X → X
  generator : ℝ → X →L[ℝ] X

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (ctx : Context X)

/-- The radial derivative exists in the graph space on an admitted chart. Inputs: hasDerivAt_apply. -/
def step1 : Prop :=
  ∀ t ∈ ctx.arc, HasDerivAt ctx.path (ctx.velocity t) t

/-- Apply the inverse to the radial defect. Inputs: S1. -/
def step2 : Prop :=
  ∀ t ∈ ctx.arc, ctx.velocity t = ctx.path t + ctx.inverse t (ctx.quadratic t (ctx.path t))

/-- The normalized motion has a skew-adjoint generator. Inputs: S2. -/
def step3 : Prop :=
  ∀ t ∈ ctx.arc, ctx.normalized t = ‖ctx.path t‖⁻¹ • ctx.path t ∧ HasDerivAt ctx.normalized
    (ctx.generator t (ctx.normalized t)) t ∧ ∀ x, (ctx.generator t).adjoint x = -ctx.generator t x

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ∀ t ∈ ctx.arc, HasDerivAt ctx.path (ctx.path t + ctx.inverse t (ctx.quadratic t (ctx.path t))) t ∧
    HasDerivAt ctx.normalized (ctx.generator t (ctx.normalized t)) t ∧ ∀ x, (ctx.generator t).adjoint x =
    -ctx.generator t x

end

end AttackOnStokes.Bridges.EH01
