import Spine.Bridges.M4_1T

/-! # M4.5T · Periodic smooth data and trajectory density

Scope. Fix the periodic Stokes graph and both its data and forcing coordinates. Record the
homogeneous critical metric on the mean-zero torus for CH01, preserving its original data
radius.

Registered identity. On Tⁿ, tr(v_j)=a_j and ‖v_j−u‖²_G=‖a_j−a‖²_s+ν⁻¹‖f_j−f‖²→0. For smooth a
take a_j=a.

Proof status in the dossier. Derived on the registered inputs. The periodic cutout covers
weighted T³ truncation and arbitrary-dimensional smooth Fourier synthesis. Combined with the
Stokes inverse and independent time approximation these give smooth-path density in the whole
graph and each smooth trace fiber.

Dossier: endpoints/subspines/M4.5T.md
-/

namespace AttackOnStokes.Bridges.M4_5T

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

/-- Real smooth transverse data and forcings are dense in the periodic coordinates. Inputs:
criticalSobolevCutoff_tendsto, cutoffCoeff_preserves_reality, cutoffCoeff_preserves_solenoidal. -/
def step1 : Prop :=
  Dense ctx.smoothData ∧ Dense ctx.smoothForce

/-- Each smoothed pair gives a physical reference smooth through the time endpoints. Inputs:
divergence_field, synthesis_smooth. -/
def step2 : Prop :=
  ∀ (a : ℕ → A) (f : ℕ → F) b g, Filter.Tendsto a Filter.atTop (nhds b) → Filter.Tendsto f
    Filter.atTop (nhds g) → (∀ n, ‖ctx.solve (a n) (f n) - ctx.solve b g‖ ^ 2 = ‖a n - b‖ ^ 2 + ‖f n
    - g‖ ^ 2 / ctx.nu) ∧ Filter.Tendsto (fun n => ctx.solve (a n) (f n)) Filter.atTop (nhds
    (ctx.solve b g))

/-- A prescribed smooth trace may be kept exactly. Inputs: S1, S2, physical_moment_summable,
field_coeff. -/
def step3 : Prop :=
  ∀ a ∈ ctx.smoothData, closure {u | u ∈ ctx.smoothPath ∧ ctx.trace u = a} = {u | ctx.trace u = a}

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M4_5T
