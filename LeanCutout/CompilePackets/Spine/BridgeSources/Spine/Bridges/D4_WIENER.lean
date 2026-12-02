import Spine.Bridges.Prelude

/-! # D4-WIENER · PERIODIC_ALL_DIMENSIONAL_WIENER_REGULARITY_INPUT

Scope. Use the unit-torus ModifiedNSE.Periodic.Admissible contract. The source defines
Θ_d(a)=(d+1)∑ᵢ∑ₖ(1+‖k‖₁)^d|âᵢ(k)|. This is a strong Fourier moment, with a different scale and
constant from CH01 and the D4 critical seminorm.

Registered identity. Θ_d(a)=(d+1)Σ_iΣ_k(1+‖k‖₁)^d|â_i(k)|, Θ_d(a)<ν ⇒ Regular_ν(a), and
⋃_{ν>0}{a:Regular_ν(a)}=Admissible(Tᵈ).

Proof status in the dossier. Derived on the registered inputs. The fixed-ν sufficient class and
the viscosity-union statements have separate direct local theorems. Neither supplies a sharp
threshold, critical Sobolev ball or exact GGH readout.

Dossier: endpoints/subspines/D4-WIENER.md
-/

namespace AttackOnStokes.Bridges.D4_WIENER

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A : Type*) where
  dim : ℕ
  weightedSum : A → ℝ
  admissible : Set A
  regular : ℝ → A → Prop

variable {A : Type*} (ctx : Context A)

/-- Each smooth admissible periodic datum has a finite explicit viscosity threshold. Inputs:
wienerWeight, initialMoment, C, viscosityThreshold, physical_moment_summable,
regular_at_witness. -/
def step1 : Prop :=
  ∀ a ∈ ctx.admissible, ∃ nu : ℝ, 0 < nu ∧ (((ctx.dim : ℝ) + 1) * ctx.weightedSum a) < nu

/-- The witness yields a physical solution at every fixed ν>Θ_d(a). Inputs: S1,
viscosityThreshold_scale, regular_scale, regular_above_fourier_threshold. -/
def step2 : Prop :=
  ∀ a ∈ ctx.admissible, ∀ nu : ℝ, 0 < nu → (((ctx.dim : ℝ) + 1) * ctx.weightedSum a) < nu →
    ctx.regular nu a

/-- The viscosity union and the guaranteed fixed-viscosity ray are different quantified
consequences. Inputs: S2, viscosityThreshold_scale, monster_theorem_regular_all_dimensions. -/
def step3 : Prop :=
  {a | ∃ nu : ℝ, 0 < nu ∧ ctx.regular nu a} = ctx.admissible

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step2 ctx ∧ {a | ∃ nu : ℝ, 0 < nu ∧ ctx.regular nu a} = ctx.admissible

end

end AttackOnStokes.Bridges.D4_WIENER
