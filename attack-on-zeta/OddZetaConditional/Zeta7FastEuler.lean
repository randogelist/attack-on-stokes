import OddZetaConditional.Zeta7RoundedEuler
import Mathlib.Data.Nat.Choose.Basic

/-!
# Factorial evaluation of the exact Euler numerators

The original `Nat.choose` definition uses the Pascal recurrence. For finite
Euler checks, its expansion can repeat the same binomial computations many
times. This module replaces it by the factorial quotient, with an explicit
zero branch outside the binomial range, and proves that every resulting
Euler numerator and rounded integer agrees with the existing definitions.

The finite examples use ordinary `decide` after that proved rewrite. Their
evaluation belongs to the assigned native E workers. This source introduces
no cofinal certificate or irrationality assumption.

PREPARED_SOURCE: this module awaits native elaboration at its exact revision.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7FastEuler

open Zeta7EulerCertificate Zeta7RoundedEuler

/-- Factorial-quotient evaluation of a binomial coefficient. -/
def fastChoose (j r : ℕ) : ℕ :=
  if r ≤ j then
    j.factorial / (r.factorial * (j - r).factorial)
  else 0

/-- The fast expression is exact, including the out-of-range case. -/
theorem choose_eq_fastChoose (j r : ℕ) :
    Nat.choose j r = fastChoose j r := by
  unfold fastChoose
  split_ifs with h
  · exact Nat.choose_eq_factorial_div_factorial h
  · exact Nat.choose_eq_zero_of_lt (lt_of_not_ge h)

/-- The same integer finite difference, using factorial binomials. -/
def fastDifferenceNumerator (J j : ℕ) : ℤ :=
  (Finset.range (j + 1)).sum (fun r =>
    (-1 : ℤ) ^ r * (fastChoose j r : ℤ) *
      ((J.factorial / (r + 1) : ℕ) : ℤ) ^ 7)

theorem differenceNumerator_eq_fastDifferenceNumerator (J j : ℕ) :
    differenceNumerator J j = fastDifferenceNumerator J j := by
  simp only [differenceNumerator, fastDifferenceNumerator, choose_eq_fastChoose]

/-- The exact Euler numerator with no recursive Pascal binomials. -/
def fastEulerNum (J : ℕ) : ℤ :=
  64 * (Finset.range J).sum (fun j =>
    (2 : ℤ) ^ (J - (j + 1)) * fastDifferenceNumerator J j)

theorem eulerNum_eq_fastEulerNum (J : ℕ) :
    eulerNum J = fastEulerNum J := by
  simp only [eulerNum, fastEulerNum,
    differenceNumerator_eq_fastDifferenceNumerator]

/-- Exact half-up rounding after the factorial-binomial replacement. -/
def fastRoundedEuler (k : ℕ) : ℤ :=
  (2 * (k.factorial : ℤ) * fastEulerNum (k * k) +
      (eulerDen (k * k) : ℤ)) /
    (2 * (eulerDen (k * k) : ℤ))

/-- Rewrite before finite evaluation to avoid the Pascal recurrence. -/
theorem roundedEuler_eq_fastRoundedEuler (k : ℕ) :
    roundedEuler k = fastRoundedEuler k := by
  simp only [roundedEuler, fastRoundedEuler, eulerNum_eq_fastEulerNum]

/- Finite checks only. The scoped budgets bound ordinary native Lean
reduction; no compiler-based decision procedure is used. -/
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem roundedEuler_seven : roundedEuler 7 = 5082 := by
  rw [roundedEuler_eq_fastRoundedEuler]
  decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem roundedEuler_eleven : roundedEuler 11 = 40250076 := by
  rw [roundedEuler_eq_fastRoundedEuler]
  decide

end AttackOnZeta.Zeta7FastEuler
