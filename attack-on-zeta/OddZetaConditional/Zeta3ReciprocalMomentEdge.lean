import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# Finite rational reciprocal moments

The s-th moment functional sends X^i to 1/(i+1)^s. It is defined by a
finite sum of rational coefficients. Its zero-th member is evaluation
at one, and its monomial values uniquely determine it as a linear map.

This edge has no project zeta, determinant, Euler-operator, analytic,
or arithmetic-cofinality dependency. The finite coefficient-polynomial
and shift formulas are exported for a later separately checked bridge.

PREPARED_SOURCE: static preparation only; no native result is claimed
for this new module.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3ReciprocalMomentEdge

open Polynomial
open scoped BigOperators

/-- A finite rational moment functional with monomial moment (i+1)^(-s). -/
def moment (s : ℕ) : ℚ[X] →ₗ[ℚ] ℚ where
  toFun p := p.sum fun i a => a / ((i : ℚ) + 1) ^ s
  map_add' p q := by
    apply Polynomial.sum_add_index
    · intro i
      simp
    · intro i a b
      exact add_div _ _ _
  map_smul' a p := by
    change (a • p).sum (fun i b => b / ((i : ℚ) + 1) ^ s) =
      a * p.sum (fun i b => b / ((i : ℚ) + 1) ^ s)
    rw [Polynomial.sum_smul_index p a _ (by intro i; simp)]
    simp only [Polynomial.sum_def, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The defining coefficient formula uses only the finite support. -/
theorem moment_apply (s : ℕ) (p : ℚ[X]) :
    moment s p = ∑ i ∈ p.support, p.coeff i / ((i : ℚ) + 1) ^ s := rfl

@[simp]
theorem moment_monomial (s i : ℕ) (a : ℚ) :
    moment s (monomial i a) = a / ((i : ℚ) + 1) ^ s := by
  change (monomial i a).sum (fun j b => b / ((j : ℚ) + 1) ^ s) = _
  exact Polynomial.sum_monomial_index a _ (by simp)

@[simp]
theorem moment_X_pow (s i : ℕ) :
    moment s (X ^ i) = 1 / ((i : ℚ) + 1) ^ s := by
  rw [Polynomial.X_pow_eq_monomial, moment_monomial]

/-- At exponent zero the moment functional is evaluation at one. -/
theorem moment_zero (p : ℚ[X]) : moment 0 p = p.eval 1 := by
  change p.sum (fun i a => a / ((i : ℚ) + 1) ^ 0) = p.eval 1
  rw [Polynomial.eval_eq_sum]
  simp only [pow_zero, div_one, one_pow, mul_one]

/-- Unit monomial values uniquely determine the rational linear functional. -/
theorem moment_unique (s : ℕ) (L : ℚ[X] →ₗ[ℚ] ℚ)
    (h : ∀ i : ℕ, L (monomial i 1) = 1 / ((i : ℚ) + 1) ^ s) :
    L = moment s := by
  apply LinearMap.ext
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, map_add, hp, hq]
  | monomial i a =>
      have hm : (monomial i a : ℚ[X]) = a • monomial i 1 := by
        simp only [Polynomial.smul_monomial, smul_eq_mul, mul_one]
      calc
        L (monomial i a) = L (a • monomial i 1) := congrArg L hm
        _ = a * L (monomial i 1) := L.map_smul a (monomial i 1)
        _ = a / ((i : ℚ) + 1) ^ s := by rw [h i]; ring
        _ = moment s (monomial i a) := (moment_monomial s i a).symm

/-- A monomial shift adds its degree to each reciprocal denominator. -/
theorem moment_X_pow_mul (s j : ℕ) (p : ℚ[X]) :
    moment s (X ^ j * p) =
      ∑ i ∈ p.support, p.coeff i / ((i : ℚ) + (j : ℚ) + 1) ^ s := by
  have hp : (∑ i ∈ p.support, monomial i (p.coeff i)) = p :=
    Polynomial.sum_monomial_eq p
  calc
    moment s (X ^ j * p) =
        moment s (X ^ j * ∑ i ∈ p.support, monomial i (p.coeff i)) :=
      congrArg (fun q : ℚ[X] => moment s (X ^ j * q)) hp.symm
    _ = ∑ i ∈ p.support, p.coeff i / ((i : ℚ) + (j : ℚ) + 1) ^ s := by
      simp only [Finset.mul_sum, map_sum, Polynomial.X_pow_mul_monomial,
        moment_monomial, Nat.cast_add]

/-- A finite coefficient vector interpreted as a rational polynomial. -/
def coefficientPolynomial {n : ℕ} (c : Fin n → ℚ) : ℚ[X] :=
  ∑ i, monomial i.val (c i)

/-- The functional reads a finite coefficient vector by the exact
reciprocal-power sum, including the empty vector. -/
theorem moment_coefficientPolynomial (s : ℕ) {n : ℕ} (c : Fin n → ℚ) :
    moment s (coefficientPolynomial c) =
      ∑ i, c i / ((i.val : ℚ) + 1) ^ s := by
  simp only [coefficientPolynomial, map_sum, moment_monomial]

theorem coefficientPolynomial_eval_one {n : ℕ} (c : Fin n → ℚ) :
    (coefficientPolynomial c).eval 1 = ∑ i, c i := by
  calc
    (coefficientPolynomial c).eval 1 = moment 0 (coefficientPolynomial c) :=
      (moment_zero _).symm
    _ = ∑ i, c i := by
      simpa only [pow_zero, div_one] using moment_coefficientPolynomial 0 c

/-- The finite shifted readout is the exact sum used by reciprocal-power
annihilation equations. No annihilation premise is introduced here. -/
theorem moment_X_pow_mul_coefficientPolynomial (s j : ℕ) {n : ℕ}
    (c : Fin n → ℚ) :
    moment s (X ^ j * coefficientPolynomial c) =
      ∑ i, c i / ((i.val : ℚ) + (j : ℚ) + 1) ^ s := by
  simp only [coefficientPolynomial, Finset.mul_sum, map_sum,
    Polynomial.X_pow_mul_monomial, moment_monomial, Nat.cast_add]

end AttackOnZeta.Zeta3ReciprocalMomentEdge
