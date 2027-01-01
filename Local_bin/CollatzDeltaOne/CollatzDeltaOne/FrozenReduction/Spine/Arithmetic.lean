import CollatzDeltaOne.FrozenReduction.Spine.Amplify

/-! Exact comparisons. All kernel reductions with large powers are over naturals. -/
namespace CollatzDeltaOne.FrozenReduction
open Filter Topology
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem cmp (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a*d < c*b) : (a : ℝ) / b < (c : ℝ) / d := by
  apply (div_lt_div_iff₀ (Nat.cast_pos.mpr hb : (0 : ℝ) < b)
    (Nat.cast_pos.mpr hd : (0 : ℝ) < d)).mpr
  exact_mod_cast h

private theorem cmpAdd (a b c d e f : ℕ) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a*d+b*c)*f < e*(b*d)) :
    (a : ℝ) / b + (c : ℝ) / d < (e : ℝ) / f := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [div_add_div _ _ hb'.ne' hd'.ne']
  apply (div_lt_div_iff₀ (mul_pos hb' hd') (Nat.cast_pos.mpr hf)).mpr
  exact_mod_cast h

theorem dyadic_lt_frozen : (1 : ℝ) / 2^52860 < decimalFloor := by
  have h := cmp 1 (2^52860) 5105969167145296222076024 (10^15937)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [decimalFloor, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h

theorem frozen_lt_interval : decimalFloor < (3 : ℝ) / 2^38053 := by
  have h := cmp 5105969167145296222076024 (10^15937) 3 (2^38053)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [decimalFloor, Nat.cast_pow, Nat.cast_ofNat] using h

theorem frozen_lt_cofinal : decimalFloor < (3 : ℝ) / 2^52861 := by
  have h := cmp 5105969167145296222076024 (10^15937) 3 (2^52861)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [decimalFloor, Nat.cast_pow, Nat.cast_ofNat] using h

theorem witness_margin :
    decimalFloor + (1 : ℝ) / 2^53360 < (1 : ℝ) / 2^52859 := by
  have h := cmpAdd 5105969167145296222076024 (10^15937) 1 (2^53360) 1 (2^52859)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [decimalFloor, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h

theorem lower_of_band (hb : IntervalBound (2^38053)) {δ : ℝ}
    (hd : HasDensity δ) : (3 : ℝ) / 2^38053 ≤ δ := by
  have h := density_floor (K := 2^38053) (by decide +kernel) hb hd
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

theorem frozen_of_band (hb : IntervalBound (2^38053)) {δ : ℝ}
    (hd : HasDensity δ) (hu : δ ≤ 1) : Frozen :=
  ⟨δ, hd, dyadic_lt_frozen, frozen_lt_interval.trans_le (lower_of_band hb hd), hu⟩

theorem witness_ratio {v : ℕ} (h : WitnessAt v) :
    (1 : ℝ) / 2^52859 ≤ ((timedOdds (2^v) (8*v)).card : ℝ) / (↑(2^v : ℕ) : ℝ) := by
  have hn : (0 : ℝ) < ((2^v : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos v)
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2^52859) hn).mpr
  rw [one_mul, mul_comm _ ((2 : ℝ)^52859)]
  unfold WitnessAt at h
  exact_mod_cast h

end CollatzDeltaOne.FrozenReduction
