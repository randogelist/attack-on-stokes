import Spine.Bridges.M4_2T
import Spine.Bridges.M4_2R

/-! # M4.2 · GGH_NATIVE_DUHAMEL_RESPONSE

Scope. Use the linear Stokes realization at fixed T. Put V=H^(s+1/2), K_u=Q(u,·)+Q(·,u), where Q
is the signed symmetric retarded Stokes image of the projected convection. Use orthogonal time
cuts in initial/forcing coordinates, carrying the trace in the first block.

Registered identity. S_ν F(u)=(u(0),u′+νAu+B(u,u)), L_u=DF(u)=I−2Q(u,·), and L_uR_u=R_uL_u=I
with ‖R_u‖≤Γ(R) for ‖u‖≤R.

Proof status in the dossier. Derived on the registered inputs. The sources implement selected
spatial pieces. The domain response derivations supply bounded two-sided differential inverses
on finite horizons. Neither bounded-layer control nor the inverse function theorem establishes
global nonlinear surjectivity.

Dossier: endpoints/subspines/M4.2.md
-/

namespace AttackOnStokes.Bridges.M4_2

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A F X : Type*) where
  linear : X → X → X
  inverse : X → X → X
  ballBound : ℝ → ℝ
  inverseNorm : X → ℝ
  trace : X → A
  graph : X → X
  coords : X → A × F
  derivative : X → F
  viscous : X → F
  convection : X → F
  quadratic : X → X → X
  safeNorm : X → ℝ

variable {A F X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Add F] (ctx : Context A F X)

/-- The response differentiates the ordinary projected NSE graph with its physical sign. Inputs:
periodicGalerkinRhs, leray_recovery, norm_rieszSymbol_le. -/
def step1 : Prop :=
  ∀ u v, ctx.coords (ctx.graph u) = (ctx.trace u, ctx.derivative u + ctx.viscous u + ctx.convection
    u) ∧ ctx.linear u v = v - (2 : ℝ) • ctx.quadratic u v

/-- The domain inverses give a map-wide derivative isomorphism and a bounded-layer quantitative
estimate. Inputs: S1. -/
def step2 : Prop :=
  (∀ u v, ctx.linear u (ctx.inverse u v) = v ∧ ctx.inverse u (ctx.linear u v) = v) ∧ (∀ R : ℝ, 0 ≤ R
    → ∀ u, ‖u‖ ≤ R → ctx.inverseNorm u ≤ ctx.ballBound R)

/-- There is a separate safe-order adapter to the original graph and its Hilbert metrics. Inputs:
S2, SOBOLEV_DIVERGENCE_PRODUCT_NORM_BOUND. -/
def step3 : Prop :=
  ∀ u, ∃ C : ℝ, ∀ v, ctx.safeNorm (ctx.inverse u v) ≤ C * ctx.safeNorm v

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (∀ u, ctx.coords (ctx.graph u) = (ctx.trace u, ctx.derivative u + ctx.viscous u + ctx.convection
    u)) ∧ (∀ u v, ctx.linear u (ctx.inverse u v) = v ∧ ctx.inverse u (ctx.linear u v) = v) ∧ (∀ R :
    ℝ, 0 ≤ R → ∀ u, ‖u‖ ≤ R → ctx.inverseNorm u ≤ ctx.ballBound R)

end

end AttackOnStokes.Bridges.M4_2
