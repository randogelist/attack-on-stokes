import Spine.Bridges.Prelude

/-! # M9.1 · FDSN_FORCED_GRAPH_IDENTITY

Scope. Fix ν>0, a classical pressure-form forced trajectory (u,p,f), and a smooth solenoidal
correction h with h(0)=0. Use the same time derivative and viscosity convention on both sides.

Registered identity. N(u+h,p,f+c(u,h))=N(u,p,f), (u+h)(0)=u(0), with
c=hₜ−νΔh+B(u,h)+B(h,u)+B(h,h).

Proof status in the dossier. Derived on the registered inputs. Exact fixed-pressure
compensated-force identity on paper in every dimension for the stated classical fields. Native
copies implement the periodic 3D gauge action; a pressure projection has separate
spatial-support requirements.

Dossier: endpoints/subspines/M9.1.md
-/

namespace AttackOnStokes.Bridges.M9_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X P A Z : Type*) where
  nu : ℝ
  dt : X → X
  lap : X → X
  convection : X → X → X
  increment : X → X → X
  residual : X → P → X → X
  trace : X → A
  permitted : X → Prop
  support : X → Set Z

variable {X P A Z : Type*} [AddCommGroup X] [Module ℝ X] (ctx : Context X P A Z)

/-- The pressure-form residual has an explicit force increment. Inputs: residualForce. -/
def step1 : Prop :=
  ∀ u h, ctx.increment u h = ctx.dt h - ctx.nu • ctx.lap h + ctx.convection u h + ctx.convection h u
    + ctx.convection h h

/-- The corrected pair preserves the complete residual and initial trace. Inputs: S1,
native_residual_momentum_on_open_slab, native_divergence_add_zero. -/
def step2 : Prop :=
  ∀ u h p f, ctx.permitted h → ctx.residual (u + h) p (f + ctx.increment u h) = ctx.residual u p f ∧
    ctx.trace (u + h) = ctx.trace u

/-- The force change is confined to the spacetime support of the correction. Inputs: S1,
residualForce_eq_of_zero_germ, tsupport_residualForce_sub_subset. -/
def step3 : Prop :=
  ∀ u h, ctx.permitted h → ctx.support (ctx.increment u h) ⊆ ctx.support h

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ ∀ u h p f, ctx.permitted h → ctx.residual (u + h) p (f + ctx.increment u h) =
    ctx.residual u p f ∧ ctx.trace (u + h) = ctx.trace u

end

end AttackOnStokes.Bridges.M9_1
