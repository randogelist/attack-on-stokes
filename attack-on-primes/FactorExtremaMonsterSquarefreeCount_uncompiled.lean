import FactorExtremaMonsterFiniteOrbit_uncompiled
import Mathlib.Data.Nat.Squarefree

/-!
# Exact factorial path count in the squarefree sector

For squarefree `n`, the canonical prime-factor list has no repeated entries.
Consequently `List.permutations` contains no duplicates, so passing to the
finite-set enumeration loses nothing.  The number of distinct factor orders,
and therefore the cardinality of each path/factorization space, is exactly

`Nat.factorial (Ω n)`.

This is an unconditional specialization of the finite-orbit package.  No
multinomial enumeration bridge is required.

The filename is deliberately marked `_uncompiled`.  Prepared source is not a
native work pass, final certification, database admission, published binary,
or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- The canonical ascending prime-factor list of a squarefree natural has no
repetitions. -/
theorem squarefree_ascendingFactors_nodup {n : ℕ}
    (hn : Squarefree n) :
    (Stripping.ascendingFactors n).Nodup := by
  simpa [Stripping.ascendingFactors] using
    hn.nodup_primeFactorsList

/-- For squarefree `n`, the raw permutation list itself has no duplicate
factor orderings. -/
theorem squarefree_permutations_nodup {n : ℕ}
    (hn : Squarefree n) :
    (Stripping.ascendingFactors n).permutations.Nodup :=
  List.nodup_permutations _
    (squarefree_ascendingFactors_nodup hn)

/-- Exact number of distinct prime-factor orderings in the squarefree sector. -/
theorem squarefree_primeFactorPermutationCount_eq_factorial
    {n : ℕ} (hn : Squarefree n) :
    primeFactorPermutationCount n = Nat.factorial (Ω n) := by
  calc
    primeFactorPermutationCount n =
        ((Stripping.ascendingFactors n).permutations.toFinset).card := rfl
    _ = (Stripping.ascendingFactors n).permutations.length :=
      List.toFinset_card_of_nodup
        (squarefree_permutations_nodup hn)
    _ = Nat.factorial ((Stripping.ascendingFactors n).length) :=
      List.length_permutations _
    _ = Nat.factorial (Ω n) := by
      rw [Stripping.ascendingFactors_length]

/-- Exact ordered-factorization cardinality in the squarefree sector. -/
theorem squarefree_orderedPrimeFactorization_card_eq_factorial
    (n : ℕ) [NeZero n] (hn : Squarefree n) :
    Fintype.card (OrderedPrimeFactorization n) =
      Nat.factorial (Ω n) := by
  rw [orderedPrimeFactorization_card_eq_count,
    squarefree_primeFactorPermutationCount_eq_factorial hn]

/-- Exact ordinary peel-path cardinality in the squarefree sector. -/
theorem squarefree_peelPath_card_eq_factorial
    (n : ℕ) [NeZero n] (hn : Squarefree n) :
    Fintype.card (PeelPath n) = Nat.factorial (Ω n) := by
  rw [peelPath_card_eq_count,
    squarefree_primeFactorPermutationCount_eq_factorial hn]

/-- Exact strict well-founded path cardinality in the squarefree sector. -/
theorem squarefree_wellFoundedPeelPath_card_eq_factorial
    (n : ℕ) [NeZero n] (hn : Squarefree n) :
    Fintype.card (WellFoundedPeelPath n) =
      Nat.factorial (Ω n) := by
  rw [wellFoundedPeelPath_card_eq_count,
    squarefree_primeFactorPermutationCount_eq_factorial hn]

/-- At squarefree `n`, all three path/factorization spaces have the same exact
factorial cardinality. -/
theorem SQUAREFREE_PATH_CARDINALITY_TRIPLE
    (n : ℕ) [NeZero n] (hn : Squarefree n) :
    Fintype.card (OrderedPrimeFactorization n) = Nat.factorial (Ω n) ∧
    Fintype.card (PeelPath n) = Nat.factorial (Ω n) ∧
    Fintype.card (WellFoundedPeelPath n) = Nat.factorial (Ω n) :=
  ⟨squarefree_orderedPrimeFactorization_card_eq_factorial n hn,
    squarefree_peelPath_card_eq_factorial n hn,
    squarefree_wellFoundedPeelPath_card_eq_factorial n hn⟩

/-- Proposition-valued universal squarefree count theorem, stated without a
free typeclass premise. -/
def UniversalSquarefreePermutationCountTheory : Prop :=
  ∀ n : ℕ, Squarefree n →
    primeFactorPermutationCount n = Nat.factorial (Ω n)

/-- Zero-input squarefree factorial-count root. -/
theorem MONSTER_THEOREM_SQUAREFREE_PERMUTATION_COUNT_ROOT :
    UniversalSquarefreePermutationCountTheory := by
  intro n hn
  exact squarefree_primeFactorPermutationCount_eq_factorial hn

/-- Capstone adjoining the exact squarefree count to the finite-orbit package. -/
structure MonsterSquarefreeCountTerminalPackage : Prop where
  finiteOrbitTerminal : MonsterFiniteOrbitTerminalPackage
  squarefreeExactCount : UniversalSquarefreePermutationCountTheory

/-- Strongest prepared zero-input root after adjoining the exact squarefree
factorial count. -/
theorem MONSTER_THEOREM_SQUAREFREE_COUNT_TERMINAL_ROOT :
    MonsterSquarefreeCountTerminalPackage where
  finiteOrbitTerminal := MONSTER_THEOREM_FINITE_ORBIT_TERMINAL_ROOT
  squarefreeExactCount :=
    MONSTER_THEOREM_SQUAREFREE_PERMUTATION_COUNT_ROOT

end Monster
end FactorExtrema
