import CollatzDeltaOne.JointCharges.Spine.Basic

/-! All large comparisons are inequalities of natural numbers. -/
namespace CollatzDeltaOne.JointCharges
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

private theorem ratio_lt (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a * d < c * b) : (a : ℝ) / b < (c : ℝ) / d := by
  apply (div_lt_div_iff₀ (Nat.cast_pos.mpr hb : (0 : ℝ) < b)
    (Nat.cast_pos.mpr hd : (0 : ℝ) < d)).mpr
  exact_mod_cast h

theorem dyadic_lt_quote :
    (1 : ℝ) / 2^47572 < (2803024747825873177827174 : ℝ) / 10^14345 := by
  have h := ratio_lt 1 (2^47572) 2803024747825873177827174 (10^14345)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow] using h

theorem quote_lt_stronger :
    (2803024747825873177827174 : ℝ) / 10^14345 < (1 : ℝ) / 2^38052 := by
  have h := ratio_lt 2803024747825873177827174 (10^14345) 1 (2^38052)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow] using h

theorem stronger_lt_floor : (1 : ℝ) / 2^38052 < (3 : ℝ) / 2^38053 := by
  have h := ratio_lt 1 (2^38052) 3 (2^38053)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow] using h

/-- The conservative decimal, ordinary and centered bounds share an exact comparison. -/
theorem ordinary_lt_quote :
    (1401512373912936588913587 : ℝ) / 10^14345 <
      (2803024747825873177827174 : ℝ) / 10^14345 := by
  have h := ratio_lt 1401512373912936588913587 (10^14345)
    2803024747825873177827174 (10^14345)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat, Nat.cast_pow] using h

end
end CollatzDeltaOne.JointCharges
