import Mathlib

set_option autoImplicit false
namespace ConditionalClosure.Reciprocal20
-- The fixed natural powers in the second comparison are only 527th powers.
-- Localize this threshold to the integer comparison.
set_option exponentiation.threshold 527 in
private theorem ratio_numerator_bound : (1561 : ℕ)^527 ≤ 2^231 * 1152^527 := by
  norm_num

set_option maxHeartbeats 1200000 in

/-- Two rational comparisons give the strict exponent margin using only
natural powers and monotonicity on the nonnegative real axis. -/
theorem parity_numeric :
    1 + (3 : ℝ) ^ ((21 : ℝ) / 43) ≤
      2 * (2 : ℝ) ^ (((21 : ℝ) / 43) * (1 - 1 / 524288) - 5004 / 100000) := by
  have h3 : (3 : ℝ) ^ ((21 : ℝ) / 43) ≤ 985 / 576 := by
    have hnat : (3 : ℕ)^21 * 576^43 ≤ 985^43 := by norm_num
    have hpow : (3 : ℝ)^21 ≤ ((985 : ℝ) / 576)^43 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast hnat
    have hr := Real.rpow_le_rpow (by positivity) hpow
      (show (0 : ℝ) ≤ 1 / 43 by norm_num)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3) 21,
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 985 / 576) 43,
        show ((21 : ℕ) : ℝ) * (1 / 43) = 21 / 43 by norm_num,
        show ((43 : ℕ) : ℝ) * (1 / 43) = 1 by norm_num,
        Real.rpow_one] at hr
    exact hr
  have h2 : (1561 : ℝ) / 1152 ≤ (2 : ℝ) ^ ((231 : ℝ) / 527) := by
    have hnat := ratio_numerator_bound
    have hpow : ((1561 : ℝ) / 1152)^527 ≤ (2 : ℝ)^231 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      exact_mod_cast hnat
    have hr := Real.rpow_le_rpow (by positivity) hpow
      (show (0 : ℝ) ≤ 1 / 527 by norm_num)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1561 / 1152) 527,
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 231,
        show ((527 : ℕ) : ℝ) * (1 / 527) = 1 by norm_num,
        show ((231 : ℕ) : ℝ) * (1 / 527) = 231 / 527 by norm_num,
        Real.rpow_one] at hr
    exact hr
  have he : (231 : ℝ) / 527 ≤ (21 / 43) * (1 - 1 / 524288) - 5004 / 100000 := by
    norm_num
  have hb := h2.trans (Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ 2 by norm_num) he)
  -- Keep the real powers out of polynomial normalization. Only the
  -- comparison of the two rational constants needs arithmetic here.
  calc
    _ ≤ 1 + (985 : ℝ) / 576 := add_le_add le_rfl h3
    _ = 2 * ((1561 : ℝ) / 1152) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)

end ConditionalClosure.Reciprocal20
