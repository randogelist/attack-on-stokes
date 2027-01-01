import CollatzDeltaOne.StrongestBound.Unconditional.Spine.Numerals
import IntervalSolution

/-!
Only this module imports the published interval proof. We need the
unrounded estimate at cutoffs at least four.
-/
namespace CollatzDeltaOne.StrongestBound.Unconditional
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000

theorem interval_count_le (N : ℕ) : CollatzInterval.D N ≤ (band N).card := by
  unfold CollatzInterval.D band
  apply card_le_card
  intro x hx
  obtain ⟨hb, h3, ho, t, _, ht, _⟩ := mem_filter.mp hx
  have he : CollatzInterval.step = step := rfl
  rw [he] at ht
  exact mem_filter.mpr ⟨hb, h3, ho, t, ht⟩

theorem interval_bound : IntervalBound (2^38053) := by
  intro n hn
  exact ((CollatzInterval.fast_count n).1 hn).trans
    (Nat.mul_le_mul_left _ (interval_count_le n))

end CollatzDeltaOne.StrongestBound.Unconditional
