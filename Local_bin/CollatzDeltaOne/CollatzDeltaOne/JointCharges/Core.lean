import CollatzDeltaOne.JointCharges.Spine.Amplification
import CollatzDeltaOne.JointCharges.Spine.Arithmetic

/-! Mathlib-only entry for the numerical consequence of the interval input. -/
namespace CollatzDeltaOne.JointCharges
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

theorem of_interval {δ : ℝ} (hi : IntervalBound (2^38053)) (hd : HasDensity δ) :
    (3 : ℝ) / 2^38053 ≤ δ ∧
    (1 : ℝ) / 2^38052 < δ ∧
    (2803024747825873177827174 : ℝ) / 10^14345 < δ ∧
    (1 : ℝ) / 2^47572 < δ := by
  have h : (3 : ℝ) / 2^38053 ≤ δ := by
    have hc := density_floor (K := 2^38053) (by decide +kernel) hi hd
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc
  have hs := stronger_lt_floor.trans_le h
  have hq := quote_lt_stronger.trans hs
  exact ⟨h, hs, hq, dyadic_lt_quote.trans hq⟩

end CollatzDeltaOne.JointCharges
