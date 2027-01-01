import CollatzMonks.CriticalResidue.Spine.Amplification
import IntervalSolution

namespace CollatzMonks.CriticalResidue
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

/-! The proof uses the unrounded part of Banthia's fast_count.
Only the strict lower endpoint and eventual hit survive projection. -/

theorem interval_count_le (N : ℕ) : CollatzInterval.D N ≤ (band N).card := by
  unfold CollatzInterval.D band
  apply card_le_card
  intro x hx
  obtain ⟨hx, h3, ho, t, _, ht, _⟩ := mem_filter.mp hx
  have he : CollatzInterval.step = step := rfl
  rw [he] at ht
  exact mem_filter.mpr ⟨hx, h3, ho, t, ht⟩

theorem interval_bound : IntervalBound (2^38053) := by
  intro n hn
  exact ((CollatzInterval.fast_count n).1 hn).trans
    (Nat.mul_le_mul_left _ (interval_count_le n))

theorem all_cutoffs (n : ℕ) (hn : 1 ≤ n) : 3 * (n+1) ≤ 2^38053 * count n :=
  finite_all (K := 2^38053) (by decide +kernel) interval_bound n hn

theorem floor_le {δ : ℝ} (hd : HasDensity δ) :
    (3 : ℝ) / 2^38053 ≤ δ := by
  have h := density_floor (K := 2^38053) (by decide +kernel) interval_bound hd
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

end
end CollatzMonks.CriticalResidue
