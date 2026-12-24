import Spine.BondRationalPolynomial
import Mathlib.Algebra.Polynomial.Derivative
namespace IsingMatching
noncomputable def bondAnchorPolynomial (R : ℕ) (u : ℚ) : Polynomial ℚ :=
  (bondFPolynomial R).comp (Polynomial.C u + Polynomial.X) -
    Polynomial.C ((bondFPolynomial R).eval u)
theorem BOND_ANCHOR_CONSTANT_ZERO (R : ℕ) (u : ℚ) :
    (bondAnchorPolynomial R u).eval 0 = 0 := by
  simp [bondAnchorPolynomial, Polynomial.eval_comp]
theorem BOND_ANCHOR_EVAL (R : ℕ) (u t : ℚ) :
    (bondAnchorPolynomial R u).eval t =
      (bondFPolynomial R).eval (u+t) - (bondFPolynomial R).eval u := by
  simp [bondAnchorPolynomial, Polynomial.eval_comp]
theorem BOND_ANCHOR_LINEAR_COEFF (R : ℕ) (u : ℚ) :
    (bondAnchorPolynomial R u).derivative.eval 0 =
      (bondFPolynomial R).derivative.eval u := by
  simp [bondAnchorPolynomial, Polynomial.derivative_comp, Polynomial.eval_comp]
end IsingMatching
