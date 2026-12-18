import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# A2 — Complete exponential Bell polynomials

The recurrence is encoded as a polynomial family in countably many
formal jet variables. The analytic composition theorem is a separate
adapter obligation; this module does not claim it yet.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A2

/-- The complete exponential Bell polynomial B_n in formal variables
X_1, X_2, ... . The recurrence is
B_(n+1) = sum_{j=0}^n choose(n,j) B_(n-j) X_(j+1). -/
def bell : ℕ → MvPolynomial ℕ ℚ
  | 0 => 1
  | n + 1 =>
      ∑ j ∈ Finset.range (n + 1),
        MvPolynomial.C (Nat.choose n j : ℚ) *
          bell (n - j) * MvPolynomial.X (j + 1)

@[simp] theorem bell_zero : bell 0 = 1 := rfl

/-- First nonconstant Bell polynomial. -/
theorem bell_one : bell 1 = MvPolynomial.X 1 := by
  simp [bell]

/-- Second complete exponential Bell polynomial. -/
theorem bell_two :
    bell 2 = MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 := by
  simp [bell]
  ring

end Secondgen.Foundations.A2
