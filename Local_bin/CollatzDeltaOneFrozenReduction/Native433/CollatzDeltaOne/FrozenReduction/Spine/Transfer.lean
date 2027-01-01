import CollatzDeltaOne.FrozenReduction.Spine.ProjectDensity
import D37Statement

/-!
The project provides the ordinary density. This module imports the exact
upstream count definition without its numerical proof. The threshold is
unrounded and the cutoff starts at four.
-/
namespace CollatzDeltaOne.FrozenReduction
open Finset
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Unrounded : Prop :=
  ∀ N : ℕ, 4 ≤ N → N ≤ 2^38053 * CollatzInterval.D N

theorem count_band (N : ℕ) : CollatzInterval.D N ≤ (band N).card := by
  unfold CollatzInterval.D band
  apply card_le_card
  intro x hx
  obtain ⟨hr, h3, ho, t, _, he, _⟩ := mem_filter.mp hx
  change step^[t] x = 1 at he
  exact mem_filter.mpr ⟨hr, h3, ho, t, he⟩

theorem band_of_unrounded (h : Unrounded) : IntervalBound (2^38053) :=
  fun N hN => (h N hN).trans (Nat.mul_le_mul_left _ (count_band N))

theorem frozen_of_unrounded (h : Unrounded) : Frozen :=
  Project.of_interval (band_of_unrounded h)

theorem cutoffs_of_unrounded (h : Unrounded) (n : ℕ) (hn : 1 ≤ n) :
    3 * (n+1) ≤ 2^38053 * count n :=
  finite_all (K := 2^38053) (by decide +kernel) (band_of_unrounded h) n hn

theorem floor_of_unrounded (h : Unrounded) :
    ∃ δ : ℝ, HasDensity δ ∧ (3 : ℝ) / 2^38053 ≤ δ ∧ δ ≤ 1 := by
  obtain ⟨δ,_,hu,hd⟩ := Project.density_exists
  exact ⟨δ,hd,lower_of_band (band_of_unrounded h) hd,hu⟩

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
  change step^[t] x = 1 at he
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hu⟩, ho, t, ht.trans (time_paid hp hu), he⟩

theorem timed_of_unrounded (h : Unrounded) (v : ℕ) (hv : 2 ≤ v) :
    2^v ≤ 2^38053 * (timedOdds (2^v) (8*v)).card := by
  have hn : 4 ≤ (2 : ℕ)^v := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hv
  exact (h (2^v) hn).trans (Nat.mul_le_mul_left _ (count_timed v))

theorem witness_of_unrounded (h : Unrounded) (v : ℕ) (hv : 2 ≤ v) : WitnessAt v := by
  have hp : (2 : ℕ)^38053 ≤ 2^52859 :=
    Nat.pow_le_pow_right (by decide) (by decide)
  exact (timed_of_unrounded h v hv).trans (Nat.mul_le_mul_right _ hp)

theorem fin_of_unrounded (h : Unrounded) : FIN :=
  witness_of_unrounded h (2^1061)
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by decide : 1 ≤ 1061))

#print axioms frozen_of_unrounded
#print axioms cutoffs_of_unrounded
#print axioms floor_of_unrounded
#print axioms fin_of_unrounded
end CollatzDeltaOne.FrozenReduction
