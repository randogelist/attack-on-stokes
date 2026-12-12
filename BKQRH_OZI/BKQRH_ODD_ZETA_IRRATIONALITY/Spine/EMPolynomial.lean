import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.EMIntegral

/-!
# Normalized Bernoulli polynomials through order twelve

The coefficient of X^j in row n is B_(n-j) / ((n-j)! j!). The first
Bernoulli number is −1/2. Normalization removes the factor n from the
derivative recurrence and puts the endpoint values in the form used
by the Euler–Maclaurin correction at 16.
-/

noncomputable section
namespace BKQ
open Polynomial

/-- Bₙ(X)/n! for n ≤ 12. The default value is outside the truncated formula. -/
def emPoly : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => X + C (-1 / 2 : ℂ)
  | 2 => C (1 / 2 : ℂ) * X ^ 2 + C (-1 / 2 : ℂ) * X + C (1 / 12 : ℂ)
  | 3 => C (1 / 6 : ℂ) * X ^ 3 + C (-1 / 4 : ℂ) * X ^ 2 + C (1 / 12 : ℂ) * X
  | 4 => C (1 / 24 : ℂ) * X ^ 4 + C (-1 / 12 : ℂ) * X ^ 3 + C (1 / 24 : ℂ) * X ^ 2 +
      C (-1 / 720 : ℂ)
  | 5 => C (1 / 120 : ℂ) * X ^ 5 + C (-1 / 48 : ℂ) * X ^ 4 + C (1 / 72 : ℂ) * X ^ 3 +
      C (-1 / 720 : ℂ) * X
  | 6 => C (1 / 720 : ℂ) * X ^ 6 + C (-1 / 240 : ℂ) * X ^ 5 + C (1 / 288 : ℂ) * X ^ 4 +
      C (-1 / 1440 : ℂ) * X ^ 2 + C (1 / 30240 : ℂ)
  | 7 => C (1 / 5040 : ℂ) * X ^ 7 + C (-1 / 1440 : ℂ) * X ^ 6 + C (1 / 1440 : ℂ) * X ^ 5 +
      C (-1 / 4320 : ℂ) * X ^ 3 + C (1 / 30240 : ℂ) * X
  | 8 => C (1 / 40320 : ℂ) * X ^ 8 + C (-1 / 10080 : ℂ) * X ^ 7 + C (1 / 8640 : ℂ) * X ^ 6 +
      C (-1 / 17280 : ℂ) * X ^ 4 + C (1 / 60480 : ℂ) * X ^ 2 + C (-1 / 1209600 : ℂ)
  | 9 => C (1 / 362880 : ℂ) * X ^ 9 + C (-1 / 80640 : ℂ) * X ^ 8 + C (1 / 60480 : ℂ) * X ^ 7 +
      C (-1 / 86400 : ℂ) * X ^ 5 + C (1 / 181440 : ℂ) * X ^ 3 + C (-1 / 1209600 : ℂ) * X
  | 10 => C (1 / 3628800 : ℂ) * X ^ 10 + C (-1 / 725760 : ℂ) * X ^ 9 +
      C (1 / 483840 : ℂ) * X ^ 8 + C (-1 / 518400 : ℂ) * X ^ 6 + C (1 / 725760 : ℂ) * X ^ 4 +
      C (-1 / 2419200 : ℂ) * X ^ 2 + C (1 / 47900160 : ℂ)
  | 11 => C (1 / 39916800 : ℂ) * X ^ 11 + C (-1 / 7257600 : ℂ) * X ^ 10 +
      C (1 / 4354560 : ℂ) * X ^ 9 + C (-1 / 3628800 : ℂ) * X ^ 7 +
      C (1 / 3628800 : ℂ) * X ^ 5 + C (-1 / 7257600 : ℂ) * X ^ 3 + C (1 / 47900160 : ℂ) * X
  | 12 => C (1 / 479001600 : ℂ) * X ^ 12 + C (-1 / 79833600 : ℂ) * X ^ 11 +
      C (1 / 43545600 : ℂ) * X ^ 10 + C (-1 / 29030400 : ℂ) * X ^ 8 +
      C (1 / 21772800 : ℂ) * X ^ 6 + C (-1 / 29030400 : ℂ) * X ^ 4 +
      C (1 / 95800320 : ℂ) * X ^ 2 + C (-691 / 1307674368000 : ℂ)
  | _ => 0

theorem emPoly_zero : emPoly 0 = 1 := rfl

set_option maxHeartbeats 3200000 in
/-- At each step the derivative is the preceding normalized polynomial. -/
theorem emPoly_deriv (r : ℕ) (hr : r < 12) :
    Polynomial.derivative (emPoly (r + 1)) = emPoly r := by
  apply Polynomial.funext
  intro z
  interval_cases r <;> norm_num1 <;>
    simp only [emPoly, derivative_add, derivative_C_mul_X_pow, derivative_C_mul_X,
      derivative_C, derivative_X, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      eval_zero, eval_one] <;>
    norm_num <;> ring

set_option maxHeartbeats 800000 in
/-- The final row agrees with the real polynomial bounded in EMBernoulli. -/
theorem emPoly_last (t : ℝ) :
    (emPoly 12).eval (t : ℂ) = (emB12 t : ℂ) / ((12 : ℕ).factorial : ℂ) := by
  simp only [emPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X, emB12]
  push_cast
  norm_num [Nat.factorial] <;> ring

set_option maxHeartbeats 3200000 in
/-- The linear polynomial contributes the endpoint jump. Higher odd rows
vanish at both ends, and even rows give exactly the correction constants. -/
theorem emPoly_edge (r : ℕ) (hr : r < 12) (e : ℂ) (he : e = 0 ∨ e = 1) :
    (emPoly (r + 1)).eval e =
      if r = 0 then e - 1 / 2 else
      if r % 2 = 1 then (emEven ((r + 1) / 2) : ℂ) / ((r + 1).factorial : ℂ) else 0 := by
  rcases he with rfl | rfl <;> interval_cases r <;> norm_num1 <;>
    simp only [emPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] <;>
    norm_num [emEven, Nat.factorial] <;> ring

end BKQ
end
