import Mathlib

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

/-- Compare the constant at 32 by taking the d-th power, then bound
the remaining factor by an integer power of the scale y. -/
private theorem scale_pow {y : ℝ} (hy : 1 ≤ y) (d : ℕ) {k : ℕ} {a c : ℝ}
    (hd : 0 < d) (he : a * (d : ℝ) = ((4 : ℕ) : ℝ)) (hle : a ≤ (k : ℝ))
    (hc : 0 ≤ c) (hpow : (32 : ℝ) ^ (4 : ℕ) ≤ c ^ d) :
    (32 * y) ^ a ≤ c * y ^ k := by
  have hn : (0 : ℝ) ≤ 32 := by norm_num
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbase : (32 : ℝ) ^ a ≤ c := by
    apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hn a) hc hd0).mp
    rw [← Real.rpow_mul hn, he]
    simpa only [Real.rpow_natCast] using hpow
  have hscale := Real.rpow_le_rpow_of_exponent_le hy hle
  rw [Real.rpow_natCast] at hscale
  rw [Real.mul_rpow hn hy0]
  exact mul_le_mul hbase hscale (Real.rpow_nonneg hy0 a) hc

private theorem scale_log {y : ℝ} (hy : 1 ≤ y) :
    2 * Real.log (32 * y) / Real.log 2 ≤ 10 * y := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv, inv_eq_one_div] at h
    linarith only [h]
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 5
    norm_num at h
    exact h
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  rw [Real.log_mul (by norm_num : (32 : ℝ) ≠ 0) hy0.ne', h32]
  linarith only [Real.log_le_sub_one_of_pos hy0, hy,
    mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hy)]

/-- The three contributions at x = 32 y cost at most 102, 16 and 80
times y squared before the common factor 7/5. -/
theorem odd_budget (x : ℝ) (hx : 32 ≤ x) :
    (7 / 5 : ℝ) * (x ^ (4 / 3 : ℝ) + x ^ (4 / 5 : ℝ) +
      (2 * Real.log x / Real.log 2) * x ^ (4 / 7 : ℝ)) ≤
    (7 / 5 : ℝ) * (198 / 1024 : ℝ) * x ^ 2 := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 1 ≤ y ∧ x = 32 * y :=
    ⟨x / 32, by linarith only [hx], by ring⟩
  have h3 : (32 * y) ^ (4 / 3 : ℝ) ≤ 102 * y ^ 2 := by
    apply scale_pow hy 3 <;> norm_num
  have h5 : (32 * y) ^ (4 / 5 : ℝ) ≤ 16 * y ^ 2 := by
    apply scale_pow hy 5 <;> norm_num
  have h7 : (32 * y) ^ (4 / 7 : ℝ) ≤ 8 * y ^ 1 := by
    apply scale_pow hy 7 <;> norm_num
  rw [pow_one] at h7
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hterm := mul_le_mul (scale_log hy) h7
    (Real.rpow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hy0) (4 / 7))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hy0)
  linarith only [h3, h5, hterm]

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
