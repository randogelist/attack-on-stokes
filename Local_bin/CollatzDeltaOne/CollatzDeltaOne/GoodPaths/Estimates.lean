import CollatzDeltaOne.GoodPaths.Increment
import CollatzDeltaOne.GoodPaths.Smooth
import CollatzDeltaOne.GoodPaths.Continuity

/-! The three finite bounds entering the summability argument. -/
namespace CollatzDeltaOne.GoodPaths

theorem jump_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
    (t : ℝ)^9 * avg (t+1) (jump t) ≤ C := increment

end CollatzDeltaOne.GoodPaths
