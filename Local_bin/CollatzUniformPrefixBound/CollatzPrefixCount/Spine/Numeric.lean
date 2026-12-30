import Mathlib

/-! All direct power comparisons here have exponents ≤ 7. The two
larger comparisons follow by monotonicity and the laws of exponents.
Each rational leaf is a norm_num proof obligation. -/
set_option autoImplicit false
namespace ConditionalClosure.Reciprocal20
set_option maxHeartbeats 800000

/-- 21 = 3 · 7 and 43 = 6 · 7 + 1. -/
private theorem upper_blocks {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (h₁ : x^3 ≤ a^6 * b) (h₂ : b^7 ≤ a) : x^21 ≤ a^43 := by
  calc
    x^21 = (x^3)^7 := pow_mul x 3 7
    _ ≤ (a^6 * b)^7 := pow_le_pow_left₀ (pow_nonneg hx _) h₁ 7
    _ = a^42 * b^7 := by rw [mul_pow, ← pow_mul]
    _ ≤ a^42 * a := mul_le_mul_of_nonneg_left h₂ (pow_nonneg ha _)
    _ = a^43 := (pow_succ a 42).symm

/-- The extra factor r allows the split 527 + 1 = 16 · 33.
The remaining exponent is 231 = 7 · 33. -/
private theorem lower_blocks {r c q u a : ℝ}
    (hr : 0 < r) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (h₁ : r^4 ≤ c) (h₂ : c^4 ≤ a^7 * q)
    (h₃ : q^6 ≤ u) (h₄ : u^5 * q^3 ≤ r) : r^527 ≤ a^231 := by
  have hr16 : r^16 ≤ a^7 * q := by
    calc
      r^16 = (r^4)^4 := pow_mul r 4 4
      _ ≤ c^4 := pow_le_pow_left₀ (pow_nonneg hr.le _) h₁ 4
      _ ≤ _ := h₂
  have hq33 : q^33 ≤ r := by
    calc
      q^33 = (q^6)^5 * q^3 := by rw [← pow_mul, ← pow_add]
      _ ≤ u^5 * q^3 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (pow_nonneg hq _) h₃ 5) (pow_nonneg hq _)
      _ ≤ _ := h₄
  apply le_of_mul_le_mul_right _ hr
  calc
    r^527 * r = (r^16)^33 := by rw [← pow_succ, ← pow_mul]
    _ ≤ (a^7 * q)^33 := pow_le_pow_left₀ (pow_nonneg hr.le _) hr16 33
    _ = a^231 * q^33 := by rw [mul_pow, ← pow_mul]
    _ ≤ a^231 * r := mul_le_mul_of_nonneg_left hq33 (pow_nonneg ha _)

private theorem upper_power : (3 : ℝ)^21 ≤ ((985 : ℝ)/576)^43 :=
  upper_blocks (x := 3) (a := 985/576) (b := 122/113) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem lower_power : ((1561 : ℝ)/1152)^527 ≤ (2 : ℝ)^231 :=
  lower_blocks (r := 1561/1152) (a := 2) (c := 6092/1807) (q := 764/757) (u := 335/317)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Root extraction works symbolically for any two positive bases.
No fixed power is expanded in the cast or fraction rewrites. -/
private theorem compare_roots {x y : ℝ} {a b : ℕ} (d : ℕ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^a ≤ y^b) :
    x ^ ((a : ℝ) / d) ≤ y ^ ((b : ℝ) / d) := by
  have hr := Real.rpow_le_rpow (pow_nonneg hx a) h
    (div_nonneg zero_le_one (Nat.cast_nonneg d))
  rw [← Real.rpow_natCast_mul hx a, ← Real.rpow_natCast_mul hy b,
    ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one] at hr
  exact hr

private theorem upper_root : (3 : ℝ) ^ ((21 : ℝ) / 43) ≤ 985 / 576 := by
  have h := compare_roots 43 (by norm_num : (0 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) ≤ 985/576) upper_power
  rw [div_self (by positivity : ((43 : ℕ) : ℝ) ≠ 0), Real.rpow_one] at h
  simpa only [Nat.cast_ofNat] using h

private theorem lower_root : (1561 : ℝ) / 1152 ≤ (2 : ℝ) ^ ((231 : ℝ) / 527) := by
  have h := compare_roots 527 (by norm_num : (0 : ℝ) ≤ 1561/1152)
    (by norm_num : (0 : ℝ) ≤ 2) lower_power
  rw [div_self (by positivity : ((527 : ℕ) : ℝ) ≠ 0), Real.rpow_one] at h
  simpa only [Nat.cast_ofNat] using h

/-- This difference is strictly positive even before weakening to ≤. -/
theorem parity_slack :
    (21 / 43 : ℝ) * (1 - 1 / 524288) - 5004 / 100000 - 231 / 527 =
      36784329 / 37127782400000 := by norm_num

theorem parity_numeric :
    1 + (3 : ℝ) ^ ((21 : ℝ) / 43) ≤
      2 * (2 : ℝ) ^ (((21 : ℝ) / 43) * (1 - 1 / 524288) - 5004 / 100000) := by
  have he : (231 : ℝ) / 527 ≤ (21 / 43) * (1 - 1 / 524288) - 5004 / 100000 := by
    apply sub_nonneg.mp
    rw [parity_slack]
    positivity
  have hb := lower_root.trans (Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ 2 by norm_num) he)
  calc
    _ ≤ 1 + (985 : ℝ) / 576 := add_le_add le_rfl upper_root
    _ = 2 * ((1561 : ℝ) / 1152) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)

/-! Reduced exponents for the optional weighted estimates. -/
namespace PrefixExponents

theorem reciprocal_gap :
    1 - 20 * (5001 / 100000 : ℝ) = -(1 / 5000 : ℝ) := by norm_num

theorem reciprocal_strict : (1 : ℝ) < 20 * (5001 / 100000) := by
  apply sub_neg.mp
  rw [reciprocal_gap]
  exact neg_neg_of_pos (by positivity)

theorem moment_gap :
    (1/20 : ℝ) - 5001/100000 = -(1/100000 : ℝ) := by norm_num

theorem moment_strict : (1/20 : ℝ) < 5001/100000 := by
  apply sub_neg.mp
  rw [moment_gap]
  exact neg_neg_of_pos (by positivity)

end PrefixExponents
end ConditionalClosure.Reciprocal20
