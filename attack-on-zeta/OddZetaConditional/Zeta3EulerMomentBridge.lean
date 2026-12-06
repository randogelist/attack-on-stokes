import OddZetaConditional.Zeta3EulerOperatorEdge
import OddZetaConditional.Zeta3ReciprocalMomentEdge
import OddZetaConditional.Zeta3AnnihilatorExistence

/-!
# The Euler resolvent of the actual reciprocal-cube annihilator

This bridge joins the independently admitted polynomial Euler operator and
finite reciprocal-moment functional. The complete exponent ladder follows
from their monomial formulas. In particular, the cube functional is exactly
the rational linear functional whose third Euler iterate is evaluation at one.

The final identities use the already constructed unique normalized
reciprocal-cube annihilator at every order. Its harmonic readout is the actual
determinant root by `coefficients_candidate_eq_root`; no new polynomial,
normalization, or annihilation hypothesis is supplied here.

These are finite algebraic identities. They give no denominator estimate,
cofinal arithmetic certificate, or irrationality conclusion.

PREPARED_SOURCE: this new bridge is prepared for assigned-worker intermediate
work-check. No native result or final certification is claimed by this file.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3EulerMomentBridge

open Polynomial
open Zeta3EulerOperatorEdge Zeta3ReciprocalMomentEdge
open scoped BigOperators

/-- One genuine Euler application lowers the reciprocal-moment exponent. -/
theorem moment_euler (s : ℕ) (p : ℚ[X]) :
    moment (s + 1) (euler p) = moment s p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [euler_add, map_add, map_add, hp, hq]
  | monomial i a =>
      rw [euler_monomial, moment_monomial, moment_monomial, pow_succ]
      have hi : (i : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hi] <;> ring

/-- The complete finite exponent ladder, with no restriction on the polynomial. -/
theorem moment_euler_iterate (s k : ℕ) (p : ℚ[X]) :
    moment (s + k) ((euler^[k]) p) = moment s p := by
  induction k with
  | zero =>
      simp only [Nat.add_zero, Function.iterate_zero_apply]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      change moment ((s + k) + 1) (euler ((euler^[k]) p)) = moment s p
      rw [moment_euler]
      exact ih

/-- At the end of the ladder the functional is evaluation at one. -/
theorem moment_euler_iterate_eval_one (k : ℕ) (p : ℚ[X]) :
    moment k ((euler^[k]) p) = p.eval 1 := by
  have h := moment_euler_iterate 0 k p
  rw [Nat.zero_add, moment_zero] at h
  exact h

/-- The reciprocal-cube functional is a third-order Euler resolvent. -/
theorem cubic_resolvent (p : ℚ[X]) :
    moment 3 ((euler^[3]) p) = p.eval 1 :=
  moment_euler_iterate_eval_one 3 p

/-- Conversely, the cubic resolvent equation determines all cube moments.
This is a characterization, not an extra premise for the canonical results. -/
theorem cubic_resolvent_unique (L : ℚ[X] →ₗ[ℚ] ℚ)
    (hL : ∀ p : ℚ[X], L ((euler^[3]) p) = p.eval 1) :
    L = moment 3 := by
  apply moment_unique 3 L
  intro i
  have hi : (i : ℚ) + 1 ≠ 0 := by positivity
  have hcoef : ((i : ℚ) + 1) ^ 3 * (1 / ((i : ℚ) + 1) ^ 3) = 1 := by
    field_simp [hi]
  have h := hL (monomial i (1 / ((i : ℚ) + 1) ^ 3))
  rw [euler_iterate_monomial, hcoef, Polynomial.eval_monomial,
    one_pow, mul_one] at h
  exact h

/-- The same resolvent written with ordinary polynomial derivatives. -/
theorem moment_cubic_differential (p : ℚ[X]) :
    moment 3 (X ^ 3 * p.derivative.derivative.derivative +
      6 * X ^ 2 * p.derivative.derivative +
      7 * X * p.derivative) = p.eval 1 - moment 3 p := by
  have hpoly :
      X ^ 3 * p.derivative.derivative.derivative +
        6 * X ^ 2 * p.derivative.derivative +
        7 * X * p.derivative = (euler^[3]) p - p := by
    rw [euler_cube_expansion]
    ring
  rw [hpoly, map_sub, cubic_resolvent]

/-- The canonical polynomial of the actual determinant family. The coefficients
are the unique normalized annihilator already constructed in the project. -/
def annihilatorPolynomial (n : ℕ) : ℚ[X] :=
  coefficientPolynomial (Zeta3AnnihilatorExistence.coefficients n)

theorem annihilatorPolynomial_eval_one (n : ℕ) :
    (annihilatorPolynomial n).eval 1 = 1 := by
  change (coefficientPolynomial (Zeta3AnnihilatorExistence.coefficients n)).eval 1 = 1
  rw [coefficientPolynomial_eval_one]
  exact (Zeta3AnnihilatorExistence.coefficients_spec n).normalized

theorem shifted_annihilator_eval_one (n j : ℕ) :
    (X ^ j * annihilatorPolynomial n).eval 1 = 1 := by
  simp only [Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, annihilatorPolynomial_eval_one, one_mul]

/-- The actual cube annihilation equations in polynomial-functional form. -/
theorem annihilatorPolynomial_annihilates (n j : ℕ) (hj : j < n) :
    moment 3 (X ^ j * annihilatorPolynomial n) = 0 := by
  change moment 3
    (X ^ j * coefficientPolynomial (Zeta3AnnihilatorExistence.coefficients n)) = 0
  rw [moment_X_pow_mul_coefficientPolynomial]
  have h := (Zeta3AnnihilatorExistence.coefficients_spec n).annihilates j hj
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- Every annihilated shift satisfies an unconditional inhomogeneous
third-order Euler equation for the actual reciprocal-cube functional. -/
theorem annihilator_inhomogeneous (n j : ℕ) (hj : j < n) :
    moment 3 ((euler^[3]) (X ^ j * annihilatorPolynomial n) -
      X ^ j * annihilatorPolynomial n) = 1 := by
  rw [map_sub, cubic_resolvent, shifted_annihilator_eval_one,
    annihilatorPolynomial_annihilates n j hj, sub_zero]

/-- The inhomogeneous equation expanded into ordinary derivatives. -/
theorem annihilator_differential (n j : ℕ) (hj : j < n) :
    moment 3
      (X ^ 3 * (X ^ j * annihilatorPolynomial n).derivative.derivative.derivative +
        6 * X ^ 2 * (X ^ j * annihilatorPolynomial n).derivative.derivative +
        7 * X * (X ^ j * annihilatorPolynomial n).derivative) = 1 := by
  rw [moment_cubic_differential, shifted_annihilator_eval_one,
    annihilatorPolynomial_annihilates n j hj, sub_zero]

end AttackOnZeta.Zeta3EulerMomentBridge
