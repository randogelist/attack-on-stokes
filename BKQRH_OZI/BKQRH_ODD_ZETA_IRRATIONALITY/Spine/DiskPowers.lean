import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskScalars
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskEulerMaclaurin

/-!
Scale the exponent by 64 to evaluate a short polynomial inside the unit
disk. The estimate below accounts for both the logarithm error and its
propagation through the final power.
-/

noncomputable section
namespace BKQ

def emPowerApprox (k : ℕ) (a : ℂ) : ℂ :=
  emExpBlock (-a * (emLogApprox k : ℂ) / 64) ^ 64

private theorem em_pow_error (x y : ℂ) (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * 2^n * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show x ^ n * x - y ^ n * y =
      (x ^ n - y ^ n) * x + y ^ n * (x - y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 := mul_le_mul ih hx (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hy n) (norm_nonneg (x - y))
    refine (add_le_add h1 h2).trans ?_
    rw [Nat.cast_succ, pow_succ]
    linarith only [show 0 ≤ (2 : ℝ)^n * ‖x - y‖ by positivity]

private theorem em_block_error (x y : ℂ) (hx : ‖x‖ ≤ 3 / 4) (hr : x.re ≤ 1 / 4)
    (he : ‖y - x‖ ≤ 1 / 10^36) :
    ‖Complex.exp x ^ 64 - emExpBlock y ^ 64‖ ≤ 1 / 10^14 := by
  have ha : ‖Complex.exp x‖ ≤ 4 / 3 := by
    rw [Complex.norm_exp]
    refine (Real.exp_le_exp.mpr hr).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).trans (by norm_num)
  have hy : ‖y‖ ≤ 1 := by
    have hu := norm_add_le (y - x) x
    rw [sub_add_cancel] at hu
    linarith
  have hd : ‖Complex.exp y - Complex.exp x‖ ≤ (4 / 3) * (2 * (1 / 10^36 : ℝ)) := by
    rw [show Complex.exp y - Complex.exp x = Complex.exp x * (Complex.exp (y - x) - 1) by
      rw [mul_sub, ← Complex.exp_add, show x + (y - x) = y by ring, mul_one], norm_mul]
    exact mul_le_mul ha ((Complex.norm_exp_sub_one_le (by linarith : ‖y - x‖ ≤ 1)).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))) (norm_nonneg _) (by norm_num)
  have hb : ‖Complex.exp x - emExpBlock y‖ ≤ 4 / 10^36 := by
    rw [norm_sub_rev] at hd
    have ht := dist_triangle (Complex.exp x) (Complex.exp y) (emExpBlock y)
    simp only [dist_eq_norm] at ht
    exact ht.trans
      ((add_le_add hd (emExpBlock_error y hy)).trans (by norm_num))
  have hg : ‖emExpBlock y‖ ≤ 2 := by
    have ht := norm_sub_le (Complex.exp x) (Complex.exp x - emExpBlock y)
    rw [sub_sub_cancel] at ht
    linarith
  refine (em_pow_error _ _ (ha.trans (by norm_num)) hg 64).trans ?_
  exact (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ ((64 : ℕ) : ℝ) * 2^(64 : ℕ))).trans (by norm_num)

theorem emPowerApprox_error (a : ℂ) (ha : ‖a‖ ≤ 15) (hr : -1 ≤ a.re)
    (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 16) :
    ‖emPower k a - emPowerApprox k a‖ ≤ 1 / 10^14 := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hl
  have h0 := Real.log_nonneg hk
  have h3 : Real.log k ≤ 3 := by
    have hu' : (k : ℝ) ≤ (2 : ℝ)^4 := by
      norm_num
      exact_mod_cast hu
    refine (Real.log_le_log (by linarith) hu').trans ?_
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  let x := -a * (Real.log k : ℂ) / 64
  let y := -a * (emLogApprox k : ℂ) / 64
  have hx : ‖x‖ ≤ 3 / 4 := by
    unfold x
    rw [norm_div, norm_mul, norm_neg, Complex.norm_of_nonneg h0, Complex.norm_ofNat]
    linarith only [mul_le_mul ha h3 h0 (by norm_num)]
  have hre : x.re ≤ 1 / 4 := by
    unfold x
    rw [Complex.div_ofNat_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith
  have he : ‖y - x‖ ≤ 1 / 10^36 := by
    unfold x y
    rw [← sub_div, ← mul_sub, norm_div, norm_mul, norm_neg, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, Complex.norm_ofNat]
    have hb := mul_le_mul ha (emLogApprox_error k hl hu) (abs_nonneg _) (by norm_num)
    linarith
  have h := em_block_error x y hx hre he
  rw [← Complex.exp_nat_mul, show ((64 : ℕ) : ℂ) * x = -a * (Real.log k : ℂ) by
    unfold x
    push_cast
    ring] at h
  exact h

end BKQ
end
