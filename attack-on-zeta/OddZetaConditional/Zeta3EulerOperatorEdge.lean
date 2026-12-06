import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# The polynomial Euler operator as an independent structural edge

The operator is defined by the actual formal derivative,

  E(p) = X * derivative(p) + p,

and its diagonal action on coefficients is proved from the polynomial
derivative API. Iteration then gives the exact eigenvalue (i+1)^k on
the degree-i monomial. The cubic expansion is a differential identity,
not a definition of E through its coefficient action.

This module imports no zeta value, moment functional, annihilator, or
irrationality criterion. A reciprocal-moment bridge is a later stage.

PREPARED_SOURCE: native acceptance of these new proof bodies is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3EulerOperatorEdge

open Polynomial

/-- The shifted Euler differential operator on rational polynomials. -/
def euler (p : ℚ[X]) : ℚ[X] := X * p.derivative + p

theorem euler_add (p q : ℚ[X]) :
    euler (p + q) = euler p + euler q := by
  simp only [euler, Polynomial.derivative_add]
  ring

theorem euler_C_mul (a : ℚ) (p : ℚ[X]) :
    euler (C a * p) = C a * euler p := by
  simp only [euler, Polynomial.derivative_C_mul]
  ring

/-- The coefficient multiplier is derived from X*d/dX + 1. -/
theorem coeff_euler (p : ℚ[X]) (i : ℕ) :
    (euler p).coeff i = ((i : ℚ) + 1) * p.coeff i := by
  cases i with
  | zero => simp [euler]
  | succ i =>
      rw [euler, Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Polynomial.coeff_derivative]
      push_cast <;> ring

/-- Every iterate has the corresponding power of the coefficient
multiplier; no degree restriction or nonzero-polynomial premise is used. -/
theorem coeff_euler_iterate (k : ℕ) (p : ℚ[X]) (i : ℕ) :
    ((euler^[k]) p).coeff i = ((i : ℚ) + 1) ^ k * p.coeff i := by
  induction k with
  | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ k ih =>
      rw [Function.iterate_succ_apply', coeff_euler, ih, pow_succ]
      ring

/-- The monomial eigenvector formula, including a zero coefficient. -/
theorem euler_iterate_monomial (k i : ℕ) (a : ℚ) :
    (euler^[k]) (monomial i a) =
      monomial i (((i : ℚ) + 1) ^ k * a) := by
  ext j
  rw [coeff_euler_iterate]
  by_cases h : j = i
  · subst j
    simp
  · simp [Polynomial.coeff_monomial, h, Ne.symm h]

theorem euler_monomial (i : ℕ) (a : ℚ) :
    euler (monomial i a) = monomial i (((i : ℚ) + 1) * a) := by
  simpa using euler_iterate_monomial 1 i a

/-- The third iterate is the explicit third-order differential operator.
This identity is independent of every moment or endpoint functional. -/
theorem euler_cube_expansion (p : ℚ[X]) :
    (euler^[3]) p =
      X ^ 3 * p.derivative.derivative.derivative +
        6 * X ^ 2 * p.derivative.derivative +
        7 * X * p.derivative + p := by
  change euler (euler (euler p)) = _
  simp only [euler, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_X, Polynomial.derivative_one] <;> ring

end AttackOnZeta.Zeta3EulerOperatorEdge
