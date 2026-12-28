import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gaussian tails and finite polynomial integrals

The n-term expansion uses powers of -x². Its odd primitive evaluates the
integral by endpoint subtraction. The scaled form covers the shifted
Gaussian windows in the certificate.
-/

noncomputable section

namespace Peng.Cert

open Finset

/-- The Gaussian is below 10⁻²⁰ outside [-7,7]. -/
theorem exp_far {x : ℝ} (h : 7 ≤ |x|) : Real.exp (-(x^2)) ≤ 1/(10:ℝ)^20 := by
  have hx : 49 ≤ x^2 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7) h 2
    rw [sq_abs] at H
    exact (by norm_num : (49:ℝ) ≤ 7^2).trans H
  have hl : (27:ℝ)/10 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he : (10:ℝ)^20 ≤ Real.exp 49 := by
    rw [show (49:ℝ) = (↑(49:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 49)
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (he.trans (Real.exp_le_exp.mpr hx))

/-- The primitive with value zero at the origin. -/
def primitive (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range n, (-1:ℝ)^k * x^(2*k+1) / ((k.factorial:ℝ) * (2*k+1))

/-- Termwise differentiation recovers the first n terms of exp(-x²). -/
theorem primitive_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (primitive n) (∑ k ∈ range n, (-(x^2))^k / (k.factorial:ℝ)) x := by
  unfold primitive
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := ((hasDerivAt_pow (2*k+1) x).const_mul ((-1:ℝ)^k)).div_const
    ((k.factorial:ℝ) * (2*k+1))
  convert! h using 1
  rw [Nat.add_sub_cancel, ← neg_one_mul (x^2), mul_pow, ← pow_mul]
  push_cast
  field_simp

/-- Exact integral of the n-term expansion, for either endpoint order. -/
theorem integral_primitive (n : ℕ) (a b : ℝ) :
    (∫ x in a..b, ∑ k ∈ range n, (-(x^2))^k / (k.factorial:ℝ)) =
      primitive n b - primitive n a := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => primitive_deriv n x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- Change of scale and translation, with no restriction on the endpoints. -/
theorem primitive_scaled_deriv (n : ℕ) {s : ℝ} (hs : s ≠ 0) (q t : ℝ) :
    HasDerivAt (fun x => s * primitive n ((q+x)/s))
      (∑ k ∈ range n, (-((q+t)^2/s^2))^k / (k.factorial:ℝ)) t := by
  have h := ((hasDerivAt_id' t).const_add q).div_const s
  have hd := ((primitive_deriv n ((q+t)/s)).comp t h).const_mul s
  rw [mul_left_comm s, mul_div_cancel₀ _ hs, mul_one, div_pow] at hd
  exact hd

/-- Endpoint formula for the window polynomial in the original coordinates. -/
theorem integral_primitive_scaled (n : ℕ) {s : ℝ} (hs : s ≠ 0) (q a b : ℝ) :
    (∫ t in a..b, ∑ k ∈ range n, (-((q+t)^2/s^2))^k / (k.factorial:ℝ)) =
      s * (primitive n ((q+b)/s) - primitive n ((q+a)/s)) := by
  rw [mul_sub]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => primitive_scaled_deriv n hs q t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

end Peng.Cert
