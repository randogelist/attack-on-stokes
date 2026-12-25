import Mathlib
import Mathlib.NumberTheory.Primorial

open Filter

namespace Erdos687Jacobs.Problem687

/-- Exact covering predicate from FormalConjectures/ErdosProblems/687.lean
at google-deepmind/formal-conjectures commit
5f2098d5aa4410777edbbc2d49b5b8671eec7835. -/
def IsCoveredByResidues (x y : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y,
    ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]

/-- Exact definition of Erdős 687's covering function Y, with the original
FormalConjectures predicate and natural-number supremum. -/
noncomputable def Y (x : ℕ) : ℕ :=
  sSup {y : ℕ | IsCoveredByResidues x y}

/-- Source-level equivalence: this local predicate is definitionally the
Green46 predicate used by FormalConjectures/ErdosProblems/687.lean. -/
theorem covering_predicate_exact
    (x y : ℕ) :
    IsCoveredByResidues x y =
      (∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y,
        ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]) := rfl

end Erdos687Jacobs.Problem687
