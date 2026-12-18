import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# A2 — Complete exponential Bell polynomial recurrence

The recurrence is total and structurally indexed by n. The canonical
sequence should be defined by well-founded recursion; its uniqueness is
a separate induction theorem. The analytic jet formula is then proved
by induction from the product/chain rule.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A2

def bellStep (B : ℕ → MvPolynomial ℕ ℚ) (n : ℕ) :
    MvPolynomial ℕ ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    MvPolynomial.C (Nat.choose n j : ℚ) *
      B (n - j) * MvPolynomial.X (j + 1)

def SatisfiesBellRecurrence (B : ℕ → MvPolynomial ℕ ℚ) : Prop :=
  B 0 = 1 ∧ ∀ n, B (n + 1) = bellStep B n

structure BellSequence where
  value : ℕ → MvPolynomial ℕ ℚ
  recurrence : SatisfiesBellRecurrence value

def BellRecurrenceUnique : Prop :=
  ∀ B C : ℕ → MvPolynomial ℕ ℚ,
    SatisfiesBellRecurrence B →
    SatisfiesBellRecurrence C →
    ∀ n, B n = C n

/-- The jet coordinates are supplied by logarithmic derivatives u_j.
The rational coefficients are transported through algebraMap ℚ ℂ. -/
def AnalyticBellJetTarget
    (f : ℂ → ℂ) (u : ℕ → ℂ) (B : ℕ → MvPolynomial ℕ ℚ) : Prop :=
  ∀ m z,
    iteratedDeriv m f z =
      f z * MvPolynomial.eval₂ (algebraMap ℚ ℂ) u (B m)

end Secondgen.Foundations.A2
