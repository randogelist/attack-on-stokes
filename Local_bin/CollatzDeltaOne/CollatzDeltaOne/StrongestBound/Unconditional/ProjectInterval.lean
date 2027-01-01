import CollatzDeltaOne.StrongestBound.Unconditional.Spine.ProjectDensity
import CollatzDeltaOne.StrongestBound.Unconditional.Spine.Numerals
import CollatzDeltaOne.PrimeTransfer.Prices.IntervalTransfer

/-! Exact interface to the existing project's interval predicate. -/
namespace CollatzDeltaOne.StrongestBound.Unconditional.Project
open Finset
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 100000

private theorem fast_le (N : ℕ) : CollatzDeltaOne.PrimeTransfer.Prices.Intervals.D N ≤ (band N).card := by
  unfold CollatzDeltaOne.PrimeTransfer.Prices.Intervals.D
    CollatzDeltaOne.PrimeTransfer.Prices.Intervals.fast band
  apply card_le_card
  intro x hx
  obtain ⟨hb,h3,ho,t,_,ht,_⟩ := mem_filter.mp hx
  have he : CollatzDensity.C = step := rfl
  rw [he] at ht
  exact mem_filter.mpr ⟨hb,h3,ho,t,ht⟩

theorem interval_of_fast_count
    (h : ∀ N : ℕ, 4 ≤ N → N ≤ 2^38053 * CollatzDeltaOne.PrimeTransfer.Prices.Intervals.D N) :
    IntervalBound (2^38053) :=
  fun n hn => (h n hn).trans (Nat.mul_le_mul_left _ (fast_le n))

theorem of_fast_count (h : ∀ N : ℕ, 4 ≤ N → N ≤ 2^38053 * CollatzDeltaOne.PrimeTransfer.Prices.Intervals.D N) :
    (∀ n : ℕ, 1 ≤ n → 3 * (n+1) ≤ 2^38053 * count n ∧
       3 * (2*n+1) ≤ 2 * (2^38053 * apCount 3 2 n)) ∧
    ∃ δ : ℝ, HasDensity δ ∧ δ ≤ 1 ∧ (3 : ℝ) / 2^38053 ≤ δ ∧
      (243322483044101087644460 : ℝ) / 10^14598 < δ ∧
      (1 : ℝ) / 2^48416 < δ := by
  have hb := interval_of_fast_count h
  obtain ⟨δ, _, hu, hd⟩ := density_exists
  exact ⟨cutoffs_of_interval hb, δ, hd, hu, transfer hb hd⟩

end CollatzDeltaOne.StrongestBound.Unconditional.Project
