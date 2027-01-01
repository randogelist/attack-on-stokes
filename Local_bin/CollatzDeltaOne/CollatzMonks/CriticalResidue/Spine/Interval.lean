import CollatzMonks.CriticalResidue.Spine.Amplification
import CollatzDeltaOne.PrimeTransfer.Prices.IntervalTransfer

namespace CollatzMonks.CriticalResidue
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

/-! The project defines the count with the two deadlines. The finite
estimate is an explicit input, and is only needed for the sharp floor. -/

open CollatzDeltaOne.PrimeTransfer.Prices.Intervals

def FastCount : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 2^38053 * D n

theorem interval_count_le (N : ℕ) : D N ≤ (band N).card := by
  unfold D fast band
  apply card_le_card
  intro x hx
  obtain ⟨hx, h3, ho, t, _, ht, _⟩ := mem_filter.mp hx
  have he : CollatzDensity.C = step := rfl
  rw [he] at ht
  exact mem_filter.mpr ⟨hx, h3, ho, t, ht⟩

theorem interval_bound (hf : FastCount) : IntervalBound (2^38053) := by
  intro n hn
  exact (hf n hn).trans
    (Nat.mul_le_mul_left _ (interval_count_le n))

theorem all_cutoffs (hf : FastCount) (n : ℕ) (hn : 1 ≤ n) : 3 * (n+1) ≤ 2^38053 * count n :=
  finite_all (K := 2^38053) (by decide +kernel) (interval_bound hf) n hn

theorem floor_le (hf : FastCount) {δ : ℝ} (hd : HasDensity δ) :
    (3 : ℝ) / 2^38053 ≤ δ := by
  have h := density_floor (K := 2^38053) (by decide +kernel) (interval_bound hf) hd
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

end
end CollatzMonks.CriticalResidue
