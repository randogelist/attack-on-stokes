import FactorExtremaMonsterSharpBounds_uncompiled

/-!
# Uncompiled work check for sharp path-count bounds

This target forces elaboration of the deduplication criterion, the generic
factorial equality criterion, the universal lower and upper bounds, the exact
squarefree equality characterization, its strict complement, the three
transported path-cardinality equivalences, and the sharp-bounds terminal root.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace SharpBoundsWorkCheck

example {α : Type*} [DecidableEq α] (l : List α) :
    l.toFinset.card = l.length ↔ l.Nodup :=
  toFinset_card_eq_length_iff_nodup l

example {α : Type*} [DecidableEq α] (l : List α) :
    l.permutations.toFinset.card = Nat.factorial (l.length) ↔
      l.Nodup :=
  distinctPermutationCount_eq_factorial_iff_nodup l

example (n : ℕ) :
    1 ≤ primeFactorPermutationCount n ∧
      primeFactorPermutationCount n ≤ Nat.factorial (Ω n) :=
  primeFactorPermutationCount_bounds n

example {n : ℕ} (hn : n ≠ 0) :
    primeFactorPermutationCount n = Nat.factorial (Ω n) ↔
      Squarefree n :=
  primeFactorPermutationCount_eq_factorial_iff_squarefree hn

example {n : ℕ} (hn : n ≠ 0) (hnot : ¬Squarefree n) :
    primeFactorPermutationCount n < Nat.factorial (Ω n) :=
  primeFactorPermutationCount_lt_factorial_of_not_squarefree hn hnot

example (n : ℕ) [NeZero n] :
    Fintype.card (OrderedPrimeFactorization n) = Nat.factorial (Ω n) ↔
      Squarefree n :=
  orderedPrimeFactorization_card_eq_factorial_iff_squarefree n

example (n : ℕ) [NeZero n] :
    Fintype.card (PeelPath n) = Nat.factorial (Ω n) ↔ Squarefree n :=
  peelPath_card_eq_factorial_iff_squarefree n

example (n : ℕ) [NeZero n] :
    Fintype.card (WellFoundedPeelPath n) = Nat.factorial (Ω n) ↔
      Squarefree n :=
  wellFoundedPeelPath_card_eq_factorial_iff_squarefree n

example {n : ℕ} (hn : IsPrimePow n) :
    primeFactorPermutationCount n = 1 :=
  primePower_attains_lower_path_bound hn

example : UniversalSharpPathCountBoundsTheory :=
  MONSTER_THEOREM_SHARP_PATH_COUNT_BOUNDS_ROOT

example : MonsterSharpBoundsTerminalPackage :=
  MONSTER_THEOREM_SHARP_BOUNDS_TERMINAL_ROOT

example : MonsterExtremalCountTerminalPackage := by
  have h := MONSTER_THEOREM_SHARP_BOUNDS_TERMINAL_ROOT
  exact h.extremalCountTerminal

end SharpBoundsWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.toFinset_card_eq_length_iff_nodup
#check @FactorExtrema.Monster.distinctPermutationCount_eq_factorial_iff_nodup
#check @FactorExtrema.Monster.primeFactorPermutationCount_bounds
#check @FactorExtrema.Monster.primeFactorPermutationCount_eq_factorial_iff_squarefree
#check @FactorExtrema.Monster.primeFactorPermutationCount_lt_factorial_of_not_squarefree
#check @FactorExtrema.Monster.orderedPrimeFactorization_card_eq_factorial_iff_squarefree
#check @FactorExtrema.Monster.peelPath_card_eq_factorial_iff_squarefree
#check @FactorExtrema.Monster.wellFoundedPeelPath_card_eq_factorial_iff_squarefree
#check @FactorExtrema.Monster.primePower_attains_lower_path_bound
#check @FactorExtrema.Monster.UniversalSharpPathCountBoundsTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_SHARP_PATH_COUNT_BOUNDS_ROOT
#check @FactorExtrema.Monster.MonsterSharpBoundsTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_SHARP_BOUNDS_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.toFinset_card_eq_length_iff_nodup
#print axioms FactorExtrema.Monster.distinctPermutationCount_eq_factorial_iff_nodup
#print axioms FactorExtrema.Monster.primeFactorPermutationCount_bounds
#print axioms FactorExtrema.Monster.primeFactorPermutationCount_eq_factorial_iff_squarefree
#print axioms FactorExtrema.Monster.primeFactorPermutationCount_lt_factorial_of_not_squarefree
#print axioms FactorExtrema.Monster.orderedPrimeFactorization_card_eq_factorial_iff_squarefree
#print axioms FactorExtrema.Monster.peelPath_card_eq_factorial_iff_squarefree
#print axioms FactorExtrema.Monster.wellFoundedPeelPath_card_eq_factorial_iff_squarefree
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_SHARP_PATH_COUNT_BOUNDS_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_SHARP_BOUNDS_TERMINAL_ROOT
