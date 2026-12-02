import Spine.Bridges.Prelude
import Spine.Bridges.B10
import Spine.Bridges.B15

/-! # B16 · Critical continuation and restart

Implementation brief: Spine/bridges/B16.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B16

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

/-- Both representatives include pressure in the common gauge on the overlap. -/
def conclusion {A V P : Type*} (a : A) (δ η T : ℝ) (front tail : ℝ → V × P)
    (prefix : A → (ℝ → V × P) → ℝ → Prop)
    (restart : (ℝ → V × P) → ℝ → Prop) (nativeOn : ℝ → A → (ℝ → V × P) → Prop) : Prop :=
  0 ≤ δ → δ < η → η < T → prefix a front T → restart tail δ →
    Set.EqOn front tail (Set.Ioo δ T) →
    ∃ U, (∀ t : ℝ, 0 < t → nativeOn t a U) ∧
      Set.EqOn U front (Set.Ico 0 T) ∧ Set.EqOn U tail (Set.Ioi δ)

end

end AttackOnStokes.Bridges.B16
