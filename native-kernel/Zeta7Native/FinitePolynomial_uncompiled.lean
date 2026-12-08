import Init.Data.Rat.Basic

/-!
# N01: native finite polynomial kernel

This module uses only Lean 4 core. Coefficients are stored in ascending
degree order. It does not import Mathlib's Polynomial, Real, Matrix, or
Tactic namespaces.

The recurrence scaledEval is the integer numerator obtained by clearing
a denominator power in a polynomial evaluated at a/b. Its exact connection
to Rat evaluation is the next proof obligation; this module exposes the
finite arithmetic object without assuming that identity.
-/ 

set_option autoImplicit false

namespace Zeta7Native

/-- Integer polynomial represented by its ascending coefficient list. -/
abbrev IntPolynomial := List Int

/-- Rational polynomial represented by its ascending coefficient list. -/
abbrev RatPolynomial := List Rat

/-- A safe degree upper bound. Trailing zero coefficients are allowed. -/
def degreeUpperBound (p : IntPolynomial) : Nat := p.length

/-- Coefficient lookup, with zero outside the stored finite support. -/
def coefficient : IntPolynomial → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: tail, i + 1 => coefficient tail i

/-- Horner evaluation of an integer polynomial in any semiring accepting
integer casts. Coefficients are stored from constant term upward. -/
def evalInt {R : Type} [Semiring R] [IntCast R]
    (p : IntPolynomial) (x : R) : R :=
  p.foldr (fun c acc => (Int.cast c) + x * acc) 0

/-- Horner evaluation of a rational polynomial at a rational argument. -/
def evalRat (p : RatPolynomial) (x : Rat) : Rat :=
  p.foldr (fun c acc => c + x * acc) 0

/-- Integer numerator recurrence for evaluation at a/b after clearing b^k.
The intended use has degreeUpperBound p <= k+1. -/
def scaledEval : IntPolynomial → Int → Int → Nat → Int
  | [], _, _, _ => 0
  | c :: tail, a, b, k =>
      c * b ^ k + a * scaledEval tail a b (k - 1)

/-- The coefficient of the constant term of a nonempty polynomial. -/
theorem coefficient_cons_zero (c : Int) (p : IntPolynomial) :
    coefficient (c :: p) 0 = c := rfl

/-- Successor coefficient lookup removes the constant coefficient. -/
theorem coefficient_cons_succ (c : Int) (p : IntPolynomial) (i : Nat) :
    coefficient (c :: p) (i + 1) = coefficient p i := rfl

/-- The empty polynomial has zero coefficients. -/
theorem coefficient_nil (i : Nat) : coefficient ([] : IntPolynomial) i = 0 := rfl

/-- The degree upper bound increases by one when a coefficient is prepended. -/
theorem degreeUpperBound_cons (c : Int) (p : IntPolynomial) :
    degreeUpperBound (c :: p) = degreeUpperBound p + 1 := by
  simp [degreeUpperBound]

/-- Horner evaluation of the empty polynomial. -/
theorem evalInt_nil {R : Type} [Semiring R] [IntCast R] (x : R) :
    evalInt ([] : IntPolynomial) x = 0 := rfl

/-- Horner evaluation of a coefficient followed by its tail. -/
theorem evalInt_cons {R : Type} [Semiring R] [IntCast R]
    (c : Int) (p : IntPolynomial) (x : R) :
    evalInt (c :: p) x = (Int.cast c) + x * evalInt p x := rfl

/-- Rational Horner evaluation of the empty polynomial. -/
theorem evalRat_nil (x : Rat) : evalRat ([] : RatPolynomial) x = 0 := rfl

/-- Rational Horner evaluation of a coefficient followed by its tail. -/
theorem evalRat_cons (c : Rat) (p : RatPolynomial) (x : Rat) :
    evalRat (c :: p) x = c + x * evalRat p x := rfl

/-- A zero polynomial has zero integer evaluation. -/
theorem evalInt_empty {R : Type} [Semiring R] [IntCast R] (x : R) :
    evalInt [] x = 0 := rfl

end Zeta7Native
