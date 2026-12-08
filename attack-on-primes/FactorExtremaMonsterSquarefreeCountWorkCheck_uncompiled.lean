import FactorExtremaMonsterSquarefreeCount_uncompiled

/-!
# Uncompiled work check for the exact squarefree path count

This target forces elaboration of the squarefree nodup bridge, preservation of
nodup through `List.permutations`, the exact factorial count, all three
transported path-cardinality statements, the universal root, and the terminal
capstone.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace SquarefreeCountWorkCheck

example {n : ℕ} (hn : Squarefree n) :
    (Stripping.ascendingFactors n).Nodup :=
  squarefree_ascendingFactors_nodup hn

example {n : ℕ} (hn : Squarefree n) :
    (Stripping.ascendingFactors n).permutations.Nodup :=
  squarefree_permutations_nodup hn

example {n : ℕ} (hn : Squarefree n) :
    primeFactorPermutationCount n = Nat.factorial (Ω n) :=
  squarefree_primeFactorPermutationCount_eq_factorial hn

example (n : ℕ) [NeZero n] (hn : Squarefree n) :
    Fintype.card (OrderedPrimeFactorization n) = Nat.factorial (Ω n) :=
  squarefree_orderedPrimeFactorization_card_eq_factorial n hn

example (n : ℕ) [NeZero n] (hn : Squarefree n) :
    Fintype.card (PeelPath n) = Nat.factorial (Ω n) :=
  squarefree_peelPath_card_eq_factorial n hn

example (n : ℕ) [NeZero n] (hn : Squarefree n) :
    Fintype.card (WellFoundedPeelPath n) = Nat.factorial (Ω n) :=
  squarefree_wellFoundedPeelPath_card_eq_factorial n hn

example (n : ℕ) [NeZero n] (hn : Squarefree n) :
    Fintype.card (OrderedPrimeFactorization n) = Nat.factorial (Ω n) ∧
    Fintype.card (PeelPath n) = Nat.factorial (Ω n) ∧
    Fintype.card (WellFoundedPeelPath n) = Nat.factorial (Ω n) :=
  SQUAREFREE_PATH_CARDINALITY_TRIPLE n hn

example : UniversalSquarefreePermutationCountTheory :=
  MONSTER_THEOREM_SQUAREFREE_PERMUTATION_COUNT_ROOT

example : MonsterSquarefreeCountTerminalPackage :=
  MONSTER_THEOREM_SQUAREFREE_COUNT_TERMINAL_ROOT

example : MonsterFiniteOrbitTerminalPackage := by
  have h := MONSTER_THEOREM_SQUAREFREE_COUNT_TERMINAL_ROOT
  exact h.finiteOrbitTerminal

end SquarefreeCountWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.squarefree_ascendingFactors_nodup
#check @FactorExtrema.Monster.squarefree_permutations_nodup
#check @FactorExtrema.Monster.squarefree_primeFactorPermutationCount_eq_factorial
#check @FactorExtrema.Monster.squarefree_orderedPrimeFactorization_card_eq_factorial
#check @FactorExtrema.Monster.squarefree_peelPath_card_eq_factorial
#check @FactorExtrema.Monster.squarefree_wellFoundedPeelPath_card_eq_factorial
#check @FactorExtrema.Monster.SQUAREFREE_PATH_CARDINALITY_TRIPLE
#check @FactorExtrema.Monster.UniversalSquarefreePermutationCountTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_SQUAREFREE_PERMUTATION_COUNT_ROOT
#check @FactorExtrema.Monster.MonsterSquarefreeCountTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_SQUAREFREE_COUNT_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.squarefree_ascendingFactors_nodup
#print axioms FactorExtrema.Monster.squarefree_permutations_nodup
#print axioms FactorExtrema.Monster.squarefree_primeFactorPermutationCount_eq_factorial
#print axioms FactorExtrema.Monster.squarefree_orderedPrimeFactorization_card_eq_factorial
#print axioms FactorExtrema.Monster.squarefree_peelPath_card_eq_factorial
#print axioms FactorExtrema.Monster.squarefree_wellFoundedPeelPath_card_eq_factorial
#print axioms FactorExtrema.Monster.SQUAREFREE_PATH_CARDINALITY_TRIPLE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_SQUAREFREE_PERMUTATION_COUNT_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_SQUAREFREE_COUNT_TERMINAL_ROOT
