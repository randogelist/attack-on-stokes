import Spine.Bridges.Prelude
import Spine.M01.CriticalStokes

/-! # B11 · Critical Stokes calibration

Implementation brief: Spine/bridges/B11.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B11

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


def conclusion {A Z : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (S : X →ₗᵢ[ℝ] Y) (join : A → Z → Y) (tr : X →L[ℝ] A) (E : A →L[ℝ] X)
    (dt stokes : X → Z) (B : X → X → Z) (Q : X →L[ℝ] X →L[ℝ] X)
    (causal : (X → X → X) → Prop) (ν : ℝ) : Prop :=
  Function.Surjective S ∧ (∀ u, S u = join (tr u) (dt u + ν • stokes u)) ∧
  (∀ a, tr (E a) = a) ∧ (∀ a w, tr w = 0 → ⟪E a, w⟫_ℝ = 0) ∧
  (∀ u, ∃! w, tr w = 0 ∧ u = E (tr u) + w) ∧
  (∀ a, S (E a) = join a 0) ∧
  (∀ u, ‖u‖ ^ 2 = ‖E (tr u)‖ ^ 2 + ‖u - E (tr u)‖ ^ 2) ∧ causal (fun u v => Q u v) ∧
  (∀ u v, Q u v = Q v u ∧ tr (Q u v) = 0 ∧
    S (Q u v) = -join 0 ((2 : ℝ)⁻¹ • (B u v + B v u))) ∧
  (∀ u, S (u - Q u u) = join (tr u) (dt u + ν • stokes u + B u u))

end

end AttackOnStokes.Bridges.B11
