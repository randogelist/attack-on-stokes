import CollatzDeltaOne.BitwiseVisits.Spine.Fast
import IntervalSolution

/-!
Rahil Banthia's proved interval estimate, retaining its two first-hit tests.
-/
namespace CollatzDeltaOne.BitwiseVisits
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

theorem interval_count_le (n : ℕ) : CollatzInterval.D n ≤ (band n).card := by
  unfold CollatzInterval.D band
  apply card_le_card
  intro x hx
  obtain ⟨hr, hm, ho, t, ht, h1, hf, hc⟩ := mem_filter.mp hx
  change step^[t] x = 1 at h1
  change ∀ i < t, step^[i] x ≠ 1 at hf
  exact mem_filter.mpr ⟨hr, hm, ho, t, ht, h1, hf, hc⟩

theorem interval_bound : IntervalBound (2^38053) := by
  intro n hn
  exact ((CollatzInterval.fast_count n).1 hn).trans
    (Nat.mul_le_mul_left _ (interval_count_le n))

theorem fast_cutoffs (n : ℕ) (hn : 1 ≤ n) :
    3 * (n+1) ≤ 2^38053 * fastCount n :=
  finite_all (K := 2^38053) (by decide +kernel) interval_bound n hn

theorem all_cutoffs (n : ℕ) (hn : 1 ≤ n) :
    3 * (n+1) ≤ 2^38053 * count n :=
  (fast_cutoffs n hn).trans (Nat.mul_le_mul_left _ (fastCount_le_count n))

theorem interval_density_floor {δ : ℝ}
    (hd : Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 δ)) :
    (3 : ℝ) / 2^38053 ≤ δ := by
  have h := density_floor (K := 2^38053) (by decide +kernel) interval_bound hd
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

end CollatzDeltaOne.BitwiseVisits
