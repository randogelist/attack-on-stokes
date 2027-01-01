import CollatzDeltaOne.FrozenReduction.Spine.ProjectDensity
import CollatzDeltaOne.PrimeTransfer.Prices.IntervalTransfer

/-! Keep the finite interval estimate explicit on the project toolchain.
    The r1 package imports its proof from IntervalSolution. -/
namespace CollatzDeltaOne.FrozenReduction.Project
open Finset Filter Topology
open CollatzDeltaOne.PrimeTransfer.Prices.Intervals
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

theorem fast_le_band (n : ℕ) : D n ≤ (band n).card := by
  unfold D fast band
  apply card_le_card
  intro x hx
  obtain ⟨hx, h3, ho, t, _, ht, _⟩ := mem_filter.mp hx
  have he : CollatzDensity.C = step := rfl
  rw [he] at ht
  exact mem_filter.mpr ⟨hx, h3, ho, t, ht⟩

theorem interval_of_fast_count
    (hf : ∀ n : ℕ, 4 ≤ n → n ≤ 2^38053 * D n) : IntervalBound (2^38053) :=
  fun n hn => (hf n hn).trans (Nat.mul_le_mul_left _ (fast_le_band n))

private theorem pos_decimal {d : ℝ} {e : ℕ} (h : 1 / (10 : ℝ)^e < d) :
    0 < d :=
  lt_trans (div_pos zero_lt_one (pow_pos (by norm_num : (0 : ℝ) < 10) e)) h

/-- The project limit exists and is positive independently of the fast count. -/
theorem positive_density : ∃ δ : ℝ, HasDensity δ ∧ 0 < δ ∧ δ ≤ 1 := by
  obtain ⟨δ, hl, hu, ht⟩ := CollatzDeltaOne.Positive.Windows.Adaptive.natural_density
  have hd : HasDensity δ := by
    simpa only [HasDensity, count_eq_prefix] using ht
  exact ⟨δ, hd, pos_decimal hl, hu⟩

/-- Only cofinally many multiples of six are needed for a density lower bound. -/
theorem cofinal_floor {p : ℕ} {δ : ℝ} (hd : HasDensity δ)
    (hc : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 6*n ≤ 2^p * D (6*n)) :
    (3 : ℝ) / 2^p ≤ δ := by
  have ht : Tendsto CollatzDeltaOne.share atTop (𝓝 δ) := by
    change Tendsto (fun n : ℕ =>
      (DensityCounts.count (CollatzDensity.Predecessor 1) (n+1) : ℝ) / n) atTop (𝓝 δ)
    simpa only [HasDensity, count_eq_prefix] using hd
  by_contra! h
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((interval_limit ht).eventually (gt_mem_nhds h))
  obtain ⟨n, hn, hb⟩ := hc (M+1)
  have hn' : 0 < n := by omega
  refine not_lt_of_ge ?_ (hM n (by omega))
  refine le_trans ?_ (normalized hn')
  have hcast : (6 : ℝ)*n ≤ (2 : ℝ)^p * D (6*n) := by exact_mod_cast hb
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hcast]

end CollatzDeltaOne.FrozenReduction.Project
