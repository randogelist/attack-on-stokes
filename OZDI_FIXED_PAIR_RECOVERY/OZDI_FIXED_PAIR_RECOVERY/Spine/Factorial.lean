import OZDI_FIXED_PAIR_RECOVERY.Spine.Growth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factorial growth at the reflected negative odd samples

The functional equation converts the reciprocal at the negative odd
integer into a factorial denominator. The complex phase absorbs the sign
of the cosine at an integral multiple of π.
-/

open Filter Polynomial
open scoped Topology

namespace OZDI.FixedPair

private theorem poly_pow_div_fact (P : Polynomial ℂ) (z : ℂ) :
    Tendsto (fun n : ℕ => P.eval (n : ℂ) * z ^ n / (n.factorial : ℂ))
      atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simpa only [eval_add, add_mul, add_div, add_zero] using hp.add hq
  | monomial d a =>
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h₁ := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
    have h₂ := (Real.summable_pow_div_factorial (2 * ‖z‖)).tendsto_atTop_zero
    have ht := (h₁.mul h₂).const_mul ‖a‖
    simp only [mul_zero] at ht
    apply ht.congr'
    filter_upwards with n
    simp only [eval_monomial, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
      mul_pow]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
    field_simp [hfac]
    <;> ring

local notation "πc" => (Real.pi : ℂ)

private theorem zeta_negative_odd (v : ℕ) (hv : 0 < v) :
    riemannZeta (1 - ((2 * v : ℕ) : ℂ)) =
      2 * ((2 * v).factorial : ℂ) * riemannZeta ((2 * v : ℕ) : ℂ) /
        (((2 * v : ℕ) : ℂ) * (2 * πc * Complex.I) ^ (2 * v)) := by
  have hr : 1 < ((2 * v : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * v by omega)
  have hneg : ∀ j : ℕ, ((2 * v : ℕ) : ℂ) ≠ -(j : ℂ) := by
    intro j h
    have hj := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hj
    linarith [show 0 ≤ (j : ℝ) by positivity]
  have hone : ((2 * v : ℕ) : ℂ) ≠ 1 := by
    intro h
    have hj := congrArg Complex.re h
    simp only [Complex.one_re, Complex.natCast_re] at hj
    linarith
  have hn : ((2 * v : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hg : Complex.Gamma ((2 * v : ℕ) : ℂ) =
      ((2 * v).factorial : ℂ) / ((2 * v : ℕ) : ℂ) := by
    apply (eq_div_iff hn).mpr
    rw [mul_comm, ← Complex.Gamma_add_one _ hn, Complex.Gamma_nat_eq_factorial]
  have hc : Complex.cos (πc * ((2 * v : ℕ) : ℂ) / 2) = (-1 : ℂ) ^ v := by
    rw [show πc * ((2 * v : ℕ) : ℂ) / 2 = (v : ℂ) * πc by push_cast; ring]
    simpa only [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] using
      congrArg Complex.ofReal (Real.cos_nat_mul_pi v)
  have hi : Complex.I ^ (2 * v) = (-1 : ℂ) ^ v := by rw [pow_mul, Complex.I_sq]
  rw [riemannZeta_one_sub hneg hone, Complex.cpow_neg, Complex.cpow_natCast,
    hg, hc, mul_pow (2 * πc) Complex.I, hi]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, inv_neg_one]
  ring

private theorem tendsto_even_gap (k : ℕ) :
    Tendsto (fun m : ℕ => 2 * (m - k)) atTop atTop := by
  refine tendsto_atTop.2 (fun n => ?_)
  filter_upwards [eventually_ge_atTop (n + k)] with m hm
  omega

theorem reflect_grows_exp (k : ℕ) (P : Polynomial ℂ) (R : ℂ) :
    Tendsto (fun m : ℕ => P.eval (2 * (m : ℂ)) * R ^ (2 * m) /
      riemannZeta (2 * (k : ℂ) + 1 - 2 * (m : ℂ))) atTop (𝓝 0) := by
  let Q : Polynomial ℂ := P.comp (X + C (2 * (k : ℂ))) * X
  have ht := ((poly_pow_div_fact Q (R * (2 * πc * Complex.I))).const_mul
    (R ^ (2 * k))).div (tendsto_zeta_nat.const_mul (2 : ℂ)) (by norm_num)
  simp only [mul_zero, zero_div] at ht
  apply (ht.comp (tendsto_even_gap k)).congr'
  filter_upwards [eventually_gt_atTop k] with m hm
  let t := 2 * (m - k)
  have hmt : t + 2 * k = 2 * m := by dsimp [t]; omega
  have he : (t : ℂ) + 2 * (k : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hmt
  have hw : 2 * (k : ℂ) + 1 - 2 * (m : ℂ) = 1 - (t : ℂ) := by
    rw [← he]
    ring
  change (R ^ (2*k) * (Q.eval (t : ℂ) * (R * (2 * πc * Complex.I)) ^ t /
    (t.factorial : ℂ))) / (2 * riemannZeta (t : ℂ)) = _
  simp only [Q, eval_mul, eval_comp, eval_add, eval_X, eval_C]
  rw [he, hw, zeta_negative_odd (m - k) (by omega)]
  rw [show R ^ (2 * m) = R ^ t * R ^ (2 * k) by rw [← pow_add, hmt]]
  rw [mul_pow R (2 * πc * Complex.I)]
  dsimp only [t]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem reflect_grows (k : ℕ) :
    (∀ᶠ m : ℕ in atTop, riemannZeta (2 * (k : ℂ) + 1 - 2 * (m : ℂ)) ≠ 0) ∧
    (∀ P : Polynomial ℂ, Tendsto (fun m : ℕ => P.eval (2 * (m : ℂ)) /
      riemannZeta (2 * (k : ℂ) + 1 - 2 * (m : ℂ))) atTop (𝓝 0)) := by
  constructor
  · have hh := (tendsto_zeta_nat.comp (tendsto_even_gap k)).eventually
      (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0))
    filter_upwards [hh, eventually_gt_atTop k] with m hm hmk
    have he : ((2 * (m - k) : ℕ) : ℂ) + 2 * (k : ℂ) = 2 * (m : ℂ) := by
      exact_mod_cast (show 2 * (m - k) + 2 * k = 2 * m by omega)
    have hw : 2 * (k : ℂ) + 1 - 2 * (m : ℂ) = 1 - ((2 * (m - k) : ℕ) : ℂ) := by
      rw [← he]
      ring
    rw [hw, zeta_negative_odd (m - k) (by omega)]
    have hpi : πc ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')) hm)
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)))
  · intro P
    simpa only [one_pow, mul_one] using reflect_grows_exp k P 1

end OZDI.FixedPair
