import Zeta7Native.FiniteRat_uncompiled

/-!
Core-only Bernoulli and weight-seven finite moments.

Use the same positive Bernoulli recurrence as the pinned Mathlib
definition, then the sign (-1)^n for the standard B_1 = -1/2 convention.
This is a proof-oriented recurrence, not a performance claim: recursive
Pascal/Bernoulli evaluation may be expensive. A tabulated implementation
and its refinement proof are a separate optimization.

No asymptotic Kummer/Smith statement or RE obligation is discharged here.
-/

set_option autoImplicit false

namespace Zeta7Native

def chooseCore : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseCore n k + chooseCore n (k + 1)

def bernoulliPositive (n : Nat) : Rat :=
  1 - sumRatFin n (fun k =>
    (chooseCore n k.val : Rat) / ((n : Rat) - (k.val : Rat) + 1) *
      bernoulliPositive k.val)
termination_by n
decreasing_by exact k.isLt

theorem bernoulliPositive_step (n : Nat) :
    bernoulliPositive n =
      1 - sumRatFin n (fun k =>
        (chooseCore n k.val : Rat) / ((n : Rat) - (k.val : Rat) + 1) *
          bernoulliPositive k.val) := by
  rw [bernoulliPositive]

def bernoulliCore (n : Nat) : Rat :=
  (-1 : Rat) ^ n * bernoulliPositive n

def harmonicSevenCore (j : Nat) : Rat :=
  sumRatFin j (fun m => 1 / ((m.val : Rat) + 1) ^ (7 : Nat))

def monomialMomentCore (n : Nat) : Rat :=
  (-1 : Rat) ^ n * (chooseCore (2 * n + 7) 5 : Rat) *
    bernoulliCore (2 * n + 2) / 6

/-- Finite polynomial moment on ascending coefficients starting at index n. -/
def polynomialMomentFrom : Nat → RatPolynomial → Rat
  | _, [] => 0
  | n, c :: cs => c * monomialMomentCore n + polynomialMomentFrom (n + 1) cs

def polynomialMomentCore (p : RatPolynomial) : Rat :=
  polynomialMomentFrom 0 p

end Zeta7Native
