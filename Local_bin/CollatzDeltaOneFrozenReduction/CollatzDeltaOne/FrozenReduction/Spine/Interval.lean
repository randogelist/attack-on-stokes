import CollatzDeltaOne.FrozenReduction.Spine.Counts
import IntervalSolution

/-! The interval dependency is restricted to this adapter. -/
namespace CollatzDeltaOne.FrozenReduction
open Finset
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 3000000

theorem count_band (N : ℕ) : CollatzInterval.D N ≤ (band N).card := by
  unfold CollatzInterval.D band
  apply card_le_card
  intro x hx
  obtain ⟨hr, h3, ho, t, _, he, _⟩ := mem_filter.mp hx
  have hs : CollatzInterval.step = step := rfl
  rw [hs] at he
  exact mem_filter.mpr ⟨hr, h3, ho, t, he⟩

theorem interval_bound : IntervalBound (2^38053) := by
  intro N hN
  exact ((CollatzInterval.fast_count N).1 hN).trans
    (Nat.mul_le_mul_left _ (count_band N))

/-- The extra deadline on odd departures is unnecessary for this consequence. -/
theorem time_paid {v x : ℕ} (hx : 0 < x) (h : x ≤ 2^v) :
    ⌊(10.42818 : ℝ) * Real.log (x : ℝ)⌋₊ ≤ 8*v := by
  apply Nat.floor_le_of_le
  have hl := Real.log_le_log (Nat.cast_pos.mpr hx : (0 : ℝ) < x)
    (Nat.cast_le.mpr h : (x : ℝ) ≤ ((2^v : ℕ) : ℝ))
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hl
  have hl2 : Real.log 2 ≤ (0.7 : ℝ) :=
    Real.log_two_lt_d9.le.trans (by norm_num)
  have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hu := hl.trans (mul_le_mul_of_nonneg_left hl2 hv)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hu, hv]

theorem count_timed (v : ℕ) :
    CollatzInterval.D (2^v) ≤ (timedOdds (2^v) (8*v)).card := by
  unfold CollatzInterval.D timedOdds
  apply card_le_card
  intro x hx
  obtain ⟨hr, h3, ho, t, ht, he, _⟩ := mem_filter.mp hx
  have hu := (mem_range.mp hr).le
  have hp : 0 < x := by omega
  have hs : CollatzInterval.step = step := rfl
  rw [hs] at he
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hu⟩, ho, t, ht.trans (time_paid hp hu), he⟩

theorem strong_witness (v : ℕ) (hv : 2 ≤ v) :
    2^v ≤ 2^38053 * (timedOdds (2^v) (8*v)).card := by
  have hn : 4 ≤ (2 : ℕ)^v := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hv
  exact ((CollatzInterval.fast_count (2^v)).1 hn).trans
    (Nat.mul_le_mul_left _ (count_timed v))

theorem witness_at (v : ℕ) (hv : 2 ≤ v) : WitnessAt v := by
  have h : (2 : ℕ)^38053 ≤ 2^52859 :=
    Nat.pow_le_pow_right (by decide) (by decide)
  exact (strong_witness v hv).trans (Nat.mul_le_mul_right _ h)

/-- Only instantiate the symbolic theorem. No expansion of the double power. -/
theorem cited_FIN : FIN :=
  witness_at (2^1061) (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by decide : 1 ≤ 1061))

end CollatzDeltaOne.FrozenReduction
