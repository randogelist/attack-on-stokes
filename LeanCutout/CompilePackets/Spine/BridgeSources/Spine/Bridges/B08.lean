import Spine.Bridges.Prelude
import Spine.M06.NormalFlow
import Spine.M06.ScalarDecay

/-! # B08 · Normal-flow closure

Implementation brief: Spine/bridges/B08.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B08

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


def conclusion (F : X → Y) (y : Y) (U velocity : ℝ → X) (L : ℝ → X →L[ℝ] Y)
    (z : ℝ → Y) (η : ℝ) : Prop :=
  let r := fun s => F (U s) - y
  let E := fun s => ‖r s‖ ^ 2 / 2
  let m := fun s => ⟪r s, L s ((L s).adjoint (z s))⟫_ℝ
  let α := η / (1 + ‖r 0‖)
  ContDiff ℝ 2 F → IsCandidateOneNormalFlow F y (U 0) U →
    (∀ s ≥ 0, L s = fderiv ℝ F (U s) ∧
      HasDerivWithinAt U (velocity s) (Set.Ici 0) s) →
    0 < η → (∀ s ≥ 0, L s ((L s).adjoint (z s)) + z s = r s ∧ η * ‖r s‖ ^ 2 ≤ m s) →
    (∀ s ≥ 0, HasDerivWithinAt E (-m s / (1 + ‖r s‖)) (Set.Ici 0) s ∧
      ‖r s‖ ≤ ‖r 0‖ * Real.exp (-α * s) ∧ ‖velocity s‖ ≤ ‖r s‖ / (2 * (1 + ‖r s‖))) ∧
    IntegrableOn (fun s => ‖velocity s‖) (Set.Ici (0 : ℝ)) ∧
    ∃ x, Filter.Tendsto U Filter.atTop (nhds x) ∧ F x = y ∧
      ∀ s ≥ 0, dist (U s) x ≤ ‖r 0‖ / (2 * α) * Real.exp (-α * s)

end

end AttackOnStokes.Bridges.B08
