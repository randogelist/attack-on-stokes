import FactorExtremaMonsterRankThreeOrbit_uncompiled

/-!
# Uncompiled work check for the exact rank-three path-count classification

This target forces elaboration of the three-element distinct-permutation
computation, the rank-three count trichotomy, all three exact structural
characterizations, the exclusive structural trichotomy, the transported finite
cardinality statements, and the terminal rank-three root.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace RankThreeOrbitWorkCheck

example {α : Type*} [DecidableEq α] (a : α) :
    distinctPermutationCount [a, a, a] = 1 :=
  distinctPermutationCount_three_all_equal a

example {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b) :
    distinctPermutationCount [a, a, b] = 3 :=
  distinctPermutationCount_three_two_one a b hab

example {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b) :
    distinctPermutationCount [a, b, a] = 3 :=
  distinctPermutationCount_three_one_two a b hab

example {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b) :
    distinctPermutationCount [a, b, b] = 3 :=
  distinctPermutationCount_three_two_tail a b hab

example {α : Type*} [DecidableEq α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    distinctPermutationCount [a, b, c] = 6 :=
  distinctPermutationCount_three_pairwise_distinct
    a b c hab hac hbc

example {α : Type*} [DecidableEq α] (a b c : α) :
    distinctPermutationCount [a, b, c] = 1 ∨
      distinctPermutationCount [a, b, c] = 3 ∨
      distinctPermutationCount [a, b, c] = 6 :=
  distinctPermutationCount_three_trichotomy a b c

example {n : ℕ} (hOmega : Ω n = 3) :
    primeFactorPermutationCount n = 1 ∨
      primeFactorPermutationCount n = 3 ∨
      primeFactorPermutationCount n = 6 :=
  rankThree_permutationCount_trichotomy hOmega

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 3) :
    primeFactorPermutationCount n = 1 ↔ IsPrimePow n :=
  rankThree_permutationCount_eq_one_iff_primePower hn hOmega

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 3) :
    primeFactorPermutationCount n = 3 ↔
      (¬IsPrimePow n ∧ ¬Squarefree n) :=
  rankThree_permutationCount_eq_three_iff_mixed hn hOmega

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 3) :
    primeFactorPermutationCount n = 6 ↔ Squarefree n :=
  rankThree_permutationCount_eq_six_iff_squarefree hn hOmega

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 3) :
    ¬n.Prime :=
  rankThree_not_prime hn hOmega

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 3) :
    (IsPrimePow n ∧ ¬Squarefree n) ∨
      ((¬IsPrimePow n ∧ ¬Squarefree n)) ∨
      (Squarefree n ∧ ¬IsPrimePow n) :=
  rankThree_structural_trichotomy hn hOmega

example (n : ℕ) [NeZero n] (hOmega : Ω n = 3) :
    Fintype.card (OrderedPrimeFactorization n) = 1 ∨
      Fintype.card (OrderedPrimeFactorization n) = 3 ∨
      Fintype.card (OrderedPrimeFactorization n) = 6 :=
  rankThree_orderedPrimeFactorization_card_trichotomy n hOmega

example (n : ℕ) [NeZero n] (hOmega : Ω n = 3) :
    Fintype.card (PeelPath n) = 1 ∨
      Fintype.card (PeelPath n) = 3 ∨
      Fintype.card (PeelPath n) = 6 :=
  rankThree_peelPath_card_trichotomy n hOmega

example (n : ℕ) [NeZero n] (hOmega : Ω n = 3) :
    Fintype.card (WellFoundedPeelPath n) = 1 ∨
      Fintype.card (WellFoundedPeelPath n) = 3 ∨
      Fintype.card (WellFoundedPeelPath n) = 6 :=
  rankThree_wellFoundedPeelPath_card_trichotomy n hOmega

example (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 3)
    (hMixed : ¬IsPrimePow n ∧ ¬Squarefree n) :
    Fintype.card (PeelPath n) = 3 :=
  rankThree_mixed_peelPath_card_eq_three n hn hOmega hMixed

example (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 3)
    (hSquarefree : Squarefree n) :
    Fintype.card (PeelPath n) = 6 :=
  rankThree_squarefree_peelPath_card_eq_six
    n hn hOmega hSquarefree

example : UniversalRankThreePathOrbitTheory :=
  MONSTER_THEOREM_RANK_THREE_PATH_ORBIT_ROOT

example : MonsterRankThreeOrbitTerminalPackage :=
  MONSTER_THEOREM_RANK_THREE_ORBIT_TERMINAL_ROOT

example : MonsterRankTwoExactOrbitTerminalPackage := by
  have h := MONSTER_THEOREM_RANK_THREE_ORBIT_TERMINAL_ROOT
  exact h.rankTwoExactOrbitTerminal

end RankThreeOrbitWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.distinctPermutationCount_three_all_equal
#check @FactorExtrema.Monster.distinctPermutationCount_three_two_one
#check @FactorExtrema.Monster.distinctPermutationCount_three_one_two
#check @FactorExtrema.Monster.distinctPermutationCount_three_two_tail
#check @FactorExtrema.Monster.distinctPermutationCount_three_pairwise_distinct
#check @FactorExtrema.Monster.distinctPermutationCount_three_trichotomy
#check @FactorExtrema.Monster.rankThree_permutationCount_trichotomy
#check @FactorExtrema.Monster.rankThree_permutationCount_eq_one_iff_primePower
#check @FactorExtrema.Monster.rankThree_permutationCount_eq_three_iff_mixed
#check @FactorExtrema.Monster.rankThree_permutationCount_eq_six_iff_squarefree
#check @FactorExtrema.Monster.rankThree_not_prime
#check @FactorExtrema.Monster.rankThree_structural_trichotomy
#check @FactorExtrema.Monster.rankThree_orderedPrimeFactorization_card_trichotomy
#check @FactorExtrema.Monster.rankThree_peelPath_card_trichotomy
#check @FactorExtrema.Monster.rankThree_wellFoundedPeelPath_card_trichotomy
#check @FactorExtrema.Monster.rankThree_mixed_peelPath_card_eq_three
#check @FactorExtrema.Monster.rankThree_squarefree_peelPath_card_eq_six
#check @FactorExtrema.Monster.UniversalRankThreePathOrbitTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_RANK_THREE_PATH_ORBIT_ROOT
#check @FactorExtrema.Monster.MonsterRankThreeOrbitTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_RANK_THREE_ORBIT_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.distinctPermutationCount_three_all_equal
#print axioms FactorExtrema.Monster.distinctPermutationCount_three_two_one
#print axioms FactorExtrema.Monster.distinctPermutationCount_three_one_two
#print axioms FactorExtrema.Monster.distinctPermutationCount_three_two_tail
#print axioms FactorExtrema.Monster.distinctPermutationCount_three_pairwise_distinct
#print axioms FactorExtrema.Monster.distinctPermutationCount_three_trichotomy
#print axioms FactorExtrema.Monster.rankThree_permutationCount_trichotomy
#print axioms FactorExtrema.Monster.rankThree_permutationCount_eq_one_iff_primePower
#print axioms FactorExtrema.Monster.rankThree_permutationCount_eq_three_iff_mixed
#print axioms FactorExtrema.Monster.rankThree_permutationCount_eq_six_iff_squarefree
#print axioms FactorExtrema.Monster.rankThree_not_prime
#print axioms FactorExtrema.Monster.rankThree_structural_trichotomy
#print axioms FactorExtrema.Monster.rankThree_orderedPrimeFactorization_card_trichotomy
#print axioms FactorExtrema.Monster.rankThree_peelPath_card_trichotomy
#print axioms FactorExtrema.Monster.rankThree_wellFoundedPeelPath_card_trichotomy
#print axioms FactorExtrema.Monster.rankThree_mixed_peelPath_card_eq_three
#print axioms FactorExtrema.Monster.rankThree_squarefree_peelPath_card_eq_six
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_RANK_THREE_PATH_ORBIT_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_RANK_THREE_ORBIT_TERMINAL_ROOT
