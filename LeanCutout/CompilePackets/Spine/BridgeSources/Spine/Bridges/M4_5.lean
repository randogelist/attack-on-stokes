import Spine.Bridges.M4_5T
import Spine.Bridges.M4_5R

/-! # M4.5 · GGH_SMOOTH_CORE_CALIBRATION

Scope. Use the onto linear Stokes graph from M4.1. On the periodic 3D critical spaces the
imported coefficient isometry sends Sobolev norm to a weighted ℓ² norm. On the general domain
use its calibrated Fourier counterpart.

Registered identity. For each smooth a, the closure in X_T of {v smooth : tr(v)=a} equals {u∈X_T
: tr(u)=a}; the unrestricted smooth reference core is dense in X_T.

Proof status in the dossier. Derived on the registered inputs. This is density of smooth
physical Stokes reference paths in their ambient graph and smooth trace fibers. It supplies no
density assertion restricted to nonlinear unforced solutions.

Dossier: endpoints/subspines/M4.5.md
-/

namespace AttackOnStokes.Bridges.M4_5

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A F X : Type*) where
  smoothData : Set A
  smoothForce : Set F
  smoothPath : Set X
  trace : X → A
  solve : A → F → X
  nu : ℝ

variable {A F X : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F] [NormedAddCommGroup X] (ctx : Context A F X)

/-- The product of the two independently constructed smooth coordinate cores is dense on each
domain. Inputs: criticalSobolevCutoff_tendsto, real_schwartz_dense_at_real. -/
def step1 : Prop :=
  Dense ctx.smoothData ∧ Dense ctx.smoothForce

/-- The actual Stokes inverse carries this density to reference paths with the correct trace.
Inputs: S1, synthesis_smooth, fourierIntegralInv_heatGaussian. -/
def step2 : Prop :=
  Dense ctx.smoothPath ∧ (∀ a ∈ ctx.smoothData, ∀ f ∈ ctx.smoothForce, ctx.solve a f ∈
    ctx.smoothPath ∧ ctx.trace (ctx.solve a f) = a)

/-- The smooth references with any fixed smooth datum a are dense in that entire trace fiber.
Inputs: S2, physical_moment_summable, field_coeff. -/
def step3 : Prop :=
  ∀ a ∈ ctx.smoothData, closure {u | u ∈ ctx.smoothPath ∧ ctx.trace u = a} = {u | ctx.trace u = a}

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M4_5
