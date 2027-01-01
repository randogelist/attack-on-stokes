import CollatzDeltaOne.AveragedPrefixes.Spine.Definitions

/-! Scale comparisons use natural cross products. -/
namespace CollatzDeltaOne.AveragedPrefixes
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem ratio_lt (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a*d < c*b) : (a : ℝ) / b < (c : ℝ) / d := by
  apply (div_lt_div_iff₀ (Nat.cast_pos.mpr hb : (0 : ℝ) < b)
    (Nat.cast_pos.mpr hd : (0 : ℝ) < d)).mpr
  exact_mod_cast h

theorem r5_binary_lt_decimal :
    (1 : ℝ) / 2^47232 < (5684690861546113563420720 : ℝ) / 10^14243 := by
  have h := ratio_lt 1 (2^47232) 5684690861546113563420720 (10^14243)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using h

theorem r5_decimal_lt_interval :
    (5684690861546113563420720 : ℝ) / 10^14243 < (3 : ℝ) / 2^38053 := by
  have h := ratio_lt 5684690861546113563420720 (10^14243) 3 (2^38053)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

theorem fast_comparison :
    (1 : ℝ)/2^47234 < (1970163721517787519927292 : ℝ)/10^14243 ∧
    (1970163721517787519927292 : ℝ)/10^14243 < (1 : ℝ)/2^47137 := by
  have h := ratio_lt 1 (2^47234) 1970163721517787519927292 (10^14243)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g := ratio_lt 1970163721517787519927292 (10^14243) 1 (2^47137)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using And.intro h g

end CollatzDeltaOne.AveragedPrefixes
