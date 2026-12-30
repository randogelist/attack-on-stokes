import Mathlib

set_option autoImplicit false

namespace ConditionalClosure.Reciprocal20

/-- Two tangent inequalities for the reciprocal power, proved by finite algebra. -/
theorem inv_power_gap (a : ℕ) {v b c : ℝ}
    (hv : 0 < v) (hb : 0 < v - b) (hc : 0 < v + c) :
    (a : ℝ) * ((b - c) / 2) / v ^ (a + 1) ≤
      (((v - b) ^ a)⁻¹ + ((v + c) ^ a)⁻¹) / 2 - (v ^ a)⁻¹ := by
  have bern (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
      1 + (n : ℝ) * (x - 1) ≤ x ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      calc
        1 + ((n : ℝ) + 1) * (x - 1)
            ≤ 1 + ((n : ℝ) + 1) * (x - 1) + (n : ℝ) * (x - 1) ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))
        _ = (1 + (n : ℝ) * (x - 1)) * x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih hx
  have tangent (z : ℝ) (hz : 0 < z) :
      (v ^ a)⁻¹ + (a : ℝ) * (v - z) / v ^ (a + 1) ≤ (z ^ a)⁻¹ := by
    have slope : (v - z) / v ≤ v / z - 1 := by
      have he : v / z - 1 = (v - z) / z := by rw [sub_div, div_self hz.ne']
      rw [he, div_le_div_iff₀ hv hz]
      nlinarith only [sq_nonneg (v - z)]
    have h : 1 + (a : ℝ) * ((v - z) / v) ≤ (v / z) ^ a :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left slope (Nat.cast_nonneg a))).trans
        (bern (v / z) (div_nonneg hv.le hz.le) a)
    rw [div_pow] at h
    calc
      (v ^ a)⁻¹ + (a : ℝ) * (v - z) / v ^ (a + 1)
          = (1 + (a : ℝ) * ((v - z) / v)) / v ^ a := by
            simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]
            ring
      _ ≤ (v ^ a / z ^ a) / v ^ a := div_le_div_of_nonneg_right h (pow_nonneg hv.le a)
      _ = (z ^ a)⁻¹ := by
        simp only [div_eq_mul_inv]
        rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero a hv.ne'), one_mul]
  rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (le_of_eq ?_) (add_le_add (tangent _ hb) (tangent _ hc))
  ring

end ConditionalClosure.Reciprocal20
