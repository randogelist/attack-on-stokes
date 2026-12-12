import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskPowers

/-!
# Error in the raw derivatives of the finite Dirichlet terms

Each derivative contributes a power of the negative logarithm. Separate
the perturbation of that power from the approximation of the exponential.
-/

noncomputable section
namespace BKQ

def emRaw (a : ℂ) (k i : ℕ) : ℂ :=
  (-(Real.log k : ℂ)) ^ i * emPower k a

def emApproxRaw (a : ℂ) (k i : ℕ) : ℂ :=
  (-(emLogApprox k : ℂ)) ^ i * emPowerApprox k a

private theorem em_log_pow_error (x y : ℂ) (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * 4 ^ n * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x n, pow_succ y n, show x ^ n * x - y ^ n * y =
      (x ^ n - y ^ n) * x + y ^ n * (x - y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h₁ := mul_le_mul ih hx (norm_nonneg _) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hy n) (norm_nonneg (x - y))
    refine (add_le_add h₁ h₂).trans ?_
    rw [Nat.cast_succ, pow_succ]
    linarith only [show 0 ≤ (4 : ℝ) ^ n * ‖x - y‖ by positivity]

private theorem em_power_le_sixteen (a : ℂ) (hr : -1 ≤ a.re)
    (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 16) : ‖emPower k a‖ ≤ 16 := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hl
  have h0 := Real.log_nonneg hk
  rw [emPower, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ Real.exp (Real.log k) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left h0 (by linarith only [hr]))
    _ = (k : ℝ) := Real.exp_log (zero_lt_one.trans_le hk)
    _ ≤ 16 := by exact_mod_cast hu

theorem emRaw_error (a : ℂ) (ha : ‖a‖ ≤ 15) (hr : -1 ≤ a.re)
    (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 16) (i : ℕ) (hi : i < 13) :
    ‖emRaw a k i - emApproxRaw a k i‖ ≤ 4 ^ i * (2 / 10^14 : ℝ) := by
  let x := -(Real.log k : ℂ)
  let y := -(emLogApprox k : ℂ)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hl
  have hx : ‖x‖ ≤ 3 := by
    unfold x
    rw [norm_neg, Complex.norm_of_nonneg (Real.log_nonneg hk)]
    have hk' : (k : ℝ) ≤ (2 : ℝ) ^ 4 := by
      norm_num
      exact_mod_cast hu
    refine (Real.log_le_log (zero_lt_one.trans_le hk) hk').trans ?_
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hd : ‖x - y‖ ≤ 1 / 10^36 := by
    rw [show x - y = -((Real.log k - emLogApprox k : ℝ) : ℂ) by
      unfold x y
      rw [Complex.ofReal_sub]
      ring, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact emLogApprox_error k hl hu
  have hy : ‖y‖ ≤ 4 := by
    have ht := norm_sub_le x (x - y)
    rw [sub_sub_cancel] at ht
    linarith only [ht, hx, hd]
  have hi' : (i : ℝ) ≤ 12 := by exact_mod_cast (show i ≤ 12 by omega)
  have hp : ‖x ^ i - y ^ i‖ ≤ 12 * 4 ^ i * (1 / 10^36 : ℝ) := by
    refine (em_log_pow_error x y (hx.trans (by norm_num)) hy i).trans ?_
    have hscale := mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ (4 : ℝ) ^ i)
    exact mul_le_mul hscale hd (norm_nonneg _) (by positivity)
  have hyi : ‖y ^ i‖ ≤ (4 : ℝ) ^ i := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hy i
  have h₁ := mul_le_mul hp (em_power_le_sixteen a hr k hl hu) (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul hyi (emPowerApprox_error a ha hr k hl hu) (norm_nonneg _) (by positivity)
  change ‖x ^ i * emPower k a - y ^ i * emPowerApprox k a‖ ≤ _
  rw [show x ^ i * emPower k a - y ^ i * emPowerApprox k a =
    (x ^ i - y ^ i) * emPower k a + y ^ i * (emPower k a - emPowerApprox k a) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add h₁ h₂).trans ?_
  linarith only [show 0 ≤ (4 : ℝ) ^ i by positivity]

end BKQ
end
