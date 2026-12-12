import Spine.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

namespace OddZetaTwoThirds

/-- BX05, the numerical step in [S1]. The extra two powers of two
leave room for the rational approximation in BX09. -/
theorem exp_size_to_dyadic_margin (r p : ℕ) (hr : 16 ≤ r) (hp : 100 * r ≤ p) :
    32 * (r : ℝ)^2 * Real.exp (-(p : ℝ)) < 1 / (2 : ℝ)^(p + 2) := by
  have hr' : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hp' : 100 * (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hr₀ : 0 < (r : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) hr'
  have h₃₂ : Real.log 32 ≤ 32 := Real.log_le_self (by norm_num)
  have hlogr : Real.log (r : ℝ) ≤ (r : ℝ) := Real.log_le_self hr₀.le
  have h₂ : Real.log 2 ≤ 3 / 4 := by linarith only [Real.log_two_lt_d9]
  have hpow := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (p : ℝ) + 2)
  have hcoeff : 0 < 32 * (r : ℝ)^2 := mul_pos (by norm_num) (pow_pos hr₀ 2)
  have hexp := Real.exp_pos (-(p : ℝ))
  have hden : 0 < (2 : ℝ)^(p + 2) := by positivity
  apply (Real.log_lt_log_iff (mul_pos hcoeff hexp) (div_pos zero_lt_one hden)).mp
  rw [Real.log_mul hcoeff.ne' hexp.ne', Real.log_exp,
    Real.log_mul (by norm_num : (32 : ℝ) ≠ 0) (pow_pos hr₀ 2).ne',
    Real.log_div one_ne_zero hden.ne', Real.log_one,
    Real.log_pow (r : ℝ) 2, Real.log_pow 2 (p + 2)]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  linarith only [hr', hp', h₃₂, hlogr, hpow]

/-- The bound on a full linear form needed for the denominator argument. -/
theorem exp_size_to_dyadic (r p : ℕ) (hr : 16 ≤ r) (hp : 100 * r ≤ p) :
    32 * (r : ℝ)^2 * Real.exp (-(p : ℝ)) < 1 / (2 : ℝ)^p := by
  refine (exp_size_to_dyadic_margin r p hr hp).trans_le ?_
  apply one_div_le_one_div_of_le (by positivity : 0 < (2 : ℝ)^p)
  rw [pow_add]
  exact le_mul_of_one_le_right (by positivity) (by norm_num)

end OddZetaTwoThirds
