import Spine.Bridges.Prelude
import Spine.M03.FinitePacket

/-! # B07 · Directional response bound

Implementation brief: Spine/bridges/B07.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B07

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


def conclusion (residual : ℝ → Y) (L : ℝ → X →L[ℝ] Y) (R : ℝ → Y →L[ℝ] X)
    (Q : ℝ → Y →L[ℝ] Y) (library : ℝ → ℕ → Submodule ℝ X) (M η : ℝ) : Prop :=
  (∀ s, (∀ x, R s (L s x) = x) ∧ (∀ y, L s (R s y) = y)) →
  (∀ s y, Q s (y + L s ((L s).adjoint y)) = L s ((L s).adjoint y)) →
  (∀ s n, FiniteDimensional ℝ (library s n)) →
  (∀ s x, ∃ seq : ℕ → X, (∀ n, seq n ∈ library s n) ∧
    Filter.Tendsto seq Filter.atTop (nhds x)) → 0 ≤ M →
  (∀ s y, Q s (y + (R s).adjoint (R s y)) = y ∧
    Q s y + (R s).adjoint (R s (Q s y)) = y) ∧
  (∀ s r, r ≠ 0 → ‖r‖ ^ 4 / (‖r‖ ^ 2 + ‖R s r‖ ^ 2) ≤ ⟪r, Q s r⟫_ℝ) ∧
  ((∀ s ≥ 0, ‖R s (residual s)‖ ≤ M * ‖residual s‖) →
    (∀ s ≥ 0, ‖residual s‖ ^ 2 / (1 + M ^ 2) ≤ ⟪residual s, Q s (residual s)⟫_ℝ) ∧
    (0 < η → η < 1 / (1 + M ^ 2) → ∀ s ≥ 0, ∃ n, ∃ h ∈ library s n,
      η * ‖residual s‖ ^ 2 ≤ packetScore (L s) (residual s) h))

/-- Even when only a zero residual is present, one admissible finite correction suffices. -/
theorem zeroResidualScore (L : X →L[ℝ] Y) (library : Submodule ℝ X) (η : ℝ) :
    ∃ h ∈ library, η * ‖(0 : Y)‖ ^ 2 ≤ packetScore L 0 h := by
  exact ⟨0, library.zero_mem, by simp [packetScore]⟩

end

end AttackOnStokes.Bridges.B07
