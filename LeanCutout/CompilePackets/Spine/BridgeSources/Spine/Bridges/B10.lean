import Spine.Bridges.Prelude
import Spine.Bridges.M3_2

/-! # B10 · Globalization

Implementation brief: Spine/bridges/B10.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B10

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

/-- A path carries velocity and pressure in the selected native gauge. -/
def conclusion {A V P : Type*} (nativeOn : ℝ → A → (ℝ → V × P) → Prop)
    (nativeGlobal : A → (ℝ → V × P) → Prop) (a : A) (T : ℕ → ℝ)
    (pair : ℕ → ℝ → V × P) (tailFrom : ℝ → (ℝ → V × P) → Prop) : Prop :=
  ((∀ n, 0 < T n ∧ nativeOn (T n) a (pair n)) →
    Filter.Tendsto T Filter.atTop Filter.atTop →
    (∀ i j, Set.EqOn (pair i) (pair j) (Set.Ico 0 (min (T i) (T j)))) →
    ∃ U, nativeGlobal a U ∧ ∀ n, Set.EqOn U (pair n) (Set.Ico 0 (T n))) ∧
  (∀ δ η t front tail, 0 ≤ δ → δ < η → η < t → nativeOn t a front → tailFrom δ tail →
    Set.EqOn front tail (Set.Ioo δ t) →
    ∃ U, nativeGlobal a U ∧ Set.EqOn U front (Set.Ico 0 t) ∧ Set.EqOn U tail (Set.Ioi δ))

end

end AttackOnStokes.Bridges.B10
