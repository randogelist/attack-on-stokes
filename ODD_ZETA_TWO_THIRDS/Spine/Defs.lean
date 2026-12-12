import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open scoped Classical

namespace OddZetaTwoThirds

def count (x : ℕ → ℝ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun k => Irrational (x k))).card

/-- A nonzero integer linear form, smaller than the reciprocal of Q. -/
def SmallForm (x : ℕ → ℝ) (S : Finset ℕ) (Q : ℕ) : Prop :=
  ∃ (c : ℤ) (b : ℕ → ℤ),
    0 < |(c : ℝ) + ∑ k ∈ S, (b k : ℝ) * x k| ∧
    (Q : ℝ) * |(c : ℝ) + ∑ k ∈ S, (b k : ℝ) * x k| < 1

end OddZetaTwoThirds

end
