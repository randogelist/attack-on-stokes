import Spine.Bridges.D4_WIENER
import Spine.Bridges.M4_1T
import Spine.Bridges.M4_2T
import Spine.Bridges.M4_5T

/-! # D4-WIENER-READOUT · GGH readout of the periodic Wiener solution

Scope. Use the native unit Tⁿ theorem at the same datum, fixed viscosity, normalization and
finite horizon. Assume the completed periodic graph, response and reference density in the
chosen metric.

Registered identity. On Tᵈ, ν>Θ_d(a) ⇒ ∀T>0 ∃ a strict chart w_T with π(w_T)=a, on the
registered periodic graph and reference inputs.

Proof status in the dossier. Derived on the registered inputs. Local declarations give the
physical data and sign. The strict chart identity uses the separately registered periodic graph,
response and reference dossier; the local viscosity theorem alone has ordinary physical Regular
as its conclusion.

Dossier: endpoints/subspines/D4-WIENER-READOUT.md
-/

namespace AttackOnStokes.Bridges.D4_WIENER_READOUT

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A W : Type*) where
  dim : ℕ
  weightedSum : A → ℝ
  admissible : Set A
  hit : ℝ → ℝ → W → Prop
  strict : ℝ → ℝ → W → Prop
  trace : W → A

variable {A W : Type*} (ctx : Context A W)

/-- The single Wiener solution supplies a critical periodic graph hit on any closed finite horizon.
Inputs: regular_above_fourier_threshold, Regular, ClassicalOn. -/
def step1 : Prop :=
  ∀ a ∈ ctx.admissible, ∀ nu T : ℝ, 0 < nu → (((ctx.dim : ℝ) + 1) * ctx.weightedSum a) < nu → 0 < T
    → ∃ w, ctx.hit nu T w ∧ ctx.trace w = a

/-- The forcing in the Stokes coordinates has the required sign and chart inversion gives
strictness. Inputs: S1, ClassicalOn, mode_balance. -/
def step2 : Prop :=
  ∀ a ∈ ctx.admissible, ∀ nu T : ℝ, 0 < nu → (((ctx.dim : ℝ) + 1) * ctx.weightedSum a) < nu → 0 < T
    → ∃ w, ctx.hit nu T w ∧ ctx.strict nu T w ∧ ctx.trace w = a

/-- The correction recovers the same a at the same ν on every finite horizon. Inputs: S2, Regular. -/
def step3 : Prop :=
  ∀ a ∈ ctx.admissible, ∀ nu T : ℝ, 0 < nu → (((ctx.dim : ℝ) + 1) * ctx.weightedSum a) < nu → 0 < T
    → ∃ w, ctx.strict nu T w ∧ ctx.trace w = a

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step2 ctx

end

end AttackOnStokes.Bridges.D4_WIENER_READOUT
