import CollatzDeltaOne.Single.Prefix.Spine.Paths.Increment
import CollatzDeltaOne.Single.Prefix.Spine.Paths.Smooth
import CollatzDeltaOne.Single.Prefix.Spine.Paths.Continuity

/-! The three finite bounds entering the summability argument. -/
namespace CollatzDeltaOne.Single.Prefix.Spine.Paths

theorem jump_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
    (t : ℝ)^9 * avg (t+1) (jump t) ≤ C := increment

end CollatzDeltaOne.Single.Prefix.Spine.Paths
