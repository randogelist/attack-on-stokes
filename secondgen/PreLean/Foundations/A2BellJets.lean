import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# A2 — Complete exponential Bell polynomial recurrence

This module specifies the Bell sequence without using a non-structural
recursive definition. A later source step will construct the canonical
sequence and prove the analytic derivative-composition identity.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A2

/-- The recurrence required of the complete exponential Bell
polynomials B_n in formal variables X_1, X_2, ... . -/
def SatisfiesBellRecurrence (B : ℕ → MvPolynomial ℕ ℚ) : Prop :=
  B 0 = 1 ∧
  ∀ n,
    B (n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        MvPolynomial.C (Nat.choose n j : ℚ) *
          B (n - j) * MvPolynomial.X (j + 1)

/-- The first three defining equations, exposed as a reusable
specification for the canonical Bell sequence. -/
structure BellSequence where
  value : ℕ → MvPolynomial ℕ ℚ
  recurrence : SatisfiesBellRecurrence value

end Secondgen.Foundations.A2
