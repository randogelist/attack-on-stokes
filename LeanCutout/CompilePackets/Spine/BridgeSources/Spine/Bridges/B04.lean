import Spine.Bridges.Prelude
import Spine.M04.DualGP

/-! # B04 · Dual Gram operators

Implementation brief: Spine/bridges/B04.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B04

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


/-- Inputs carrying dagger, kernel projection and the functional-calculus realizations
are to be identified with the closed-range operators in the brief. -/
def conclusion {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : X →L[ℝ] Y) (dagger : Y →L[ℝ] X)
    (Gdag QG QH Pker : Y →L[ℝ] Y) (Cdag invShift : K →L[ℝ] K)
    (r z : Y) (b : K) (ρ : ℝ) : Prop :=
  let H := dagger.adjoint.comp dagger
  let moments := fun n : ℕ => ∑ j ∈ Finset.range n, ⟪r, (QH^[j+1]) r⟫_ℝ
  (∀ y, QG (y + L (L.adjoint y)) = L (L.adjoint y)) →
  (∀ y, QH (y + H y) = H y) →
  H = Gdag ∧ (∀ y, QG y + QH y + Pker y = y) ∧
    (‖r‖ ^ 2 - ⟪b, Cdag b⟫_ℝ) + ⟪b, invShift b⟫_ℝ + ⟪b, Cdag (invShift b)⟫_ℝ = ‖r‖ ^ 2 ∧
    (L (L.adjoint z) + z = r →
      ⟪r, QG r⟫_ℝ = ‖L (L.adjoint z)‖ ^ 2 + ‖L.adjoint z‖ ^ 2) ∧
    Filter.Tendsto moments Filter.atTop (nhds (‖dagger r‖ ^ 2)) ∧
    (‖QH‖ ≤ ρ → ρ < 1 → ∀ n, moments n ≤ ‖dagger r‖ ^ 2 ∧
      ‖dagger r‖ ^ 2 ≤ moments n + ‖r‖ ^ 2 * ρ ^ (n + 1) / (1 - ρ))

end

end AttackOnStokes.Bridges.B04
