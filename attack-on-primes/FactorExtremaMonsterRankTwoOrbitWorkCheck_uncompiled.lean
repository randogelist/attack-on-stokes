import FactorExtremaMonsterRankTwoOrbit_uncompiled

/-!
# Uncompiled work check for the exact rank-two path-orbit classification

This target forces elaboration of the count dichotomy, both exact structural
characterizations, non-primality, exclusive prime-power/squarefree structure,
canonical endpoint distinctness, the three transported finite-cardinality
statements, and the terminal rank-two root.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace RankTwoOrbitWorkCheck

example {n : ℕ} (hOmega : Ω n = 2) :
    primeFactorPermutationCount n = 1 ∨
      primeFactorPermutationCount n = 2 :=
  rankTwo_permutationCount_eq_one_or_two hOmega

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2) :
    primeFactorPermutationCount n = 1 ↔ IsPrimePow n :=
  rankTwo_permutationCount_eq_one_iff_primePower hn hOmega

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2) :
    primeFactorPermutationCount n = 2 ↔ Squarefree n :=
  rankTwo_permutationCount_eq_two_iff_squarefree hn hOmega

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2) :
    ¬n.Prime :=
  rankTwo_not_prime hn hOmega

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2) :
    ¬(IsPrimePow n ∧ Squarefree n) :=
  rankTwo_not_primePower_and_squarefree hn hOmega

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2) :
    IsPrimePow n ∨ Squarefree n :=
  rankTwo_primePower_or_squarefree hn hOmega

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2) :
    (IsPrimePow n ∧ ¬Squarefree n) ∨
      (Squarefree n ∧ ¬IsPrimePow n) :=
  rankTwo_primePower_xor_squarefree hn hOmega

example {n : ℕ} (hn : 1 < n)
    (hEq : leastPeelPath hn = greatestPeelPath hn) :
    IsPrimePow n :=
  primePower_of_leastPeelPath_eq_greatest hn hEq

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2)
    (hSquarefree : Squarefree n) :
    leastPeelPath hn ≠ greatestPeelPath hn :=
  rankTwo_squarefree_leastPeelPath_ne_greatest
    hn hOmega hSquarefree

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2)
    (hSquarefree : Squarefree n) :
    leastWellFoundedPeelPath hn ≠ greatestWellFoundedPeelPath hn :=
  rankTwo_squarefree_leastWellFounded_ne_greatest
    hn hOmega hSquarefree

example (n : ℕ) [NeZero n] (hOmega : Ω n = 2) :
    Fintype.card (OrderedPrimeFactorization n) = 1 ∨
      Fintype.card (OrderedPrimeFactorization n) = 2 :=
  rankTwo_orderedPrimeFactorization_card_eq_one_or_two n hOmega

example (n : ℕ) [NeZero n] (hOmega : Ω n = 2) :
    Fintype.card (PeelPath n) = 1 ∨
      Fintype.card (PeelPath n) = 2 :=
  rankTwo_peelPath_card_eq_one_or_two n hOmega

example (n : ℕ) [NeZero n] (hOmega : Ω n = 2) :
    Fintype.card (WellFoundedPeelPath n) = 1 ∨
      Fintype.card (WellFoundedPeelPath n) = 2 :=
  rankTwo_wellFoundedPeelPath_card_eq_one_or_two n hOmega

example (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    Fintype.card (PeelPath n) = 2 :=
  rankTwo_squarefree_peelPath_card_eq_two
    n hn hOmega hSquarefree

example (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    Fintype.card (WellFoundedPeelPath n) = 2 :=
  rankTwo_squarefree_wellFoundedPeelPath_card_eq_two
    n hn hOmega hSquarefree

example (n : ℕ) [NeZero n] (hPrimePower : IsPrimePow n) :
    Fintype.card (PeelPath n) = 1 :=
  rankTwo_primePower_peelPath_card_eq_one n hPrimePower

example : UniversalRankTwoPathOrbitTheory :=
  MONSTER_THEOREM_RANK_TWO_PATH_ORBIT_ROOT

example : MonsterRankTwoOrbitTerminalPackage :=
  MONSTER_THEOREM_RANK_TWO_ORBIT_TERMINAL_ROOT

example : MonsterPrimeIntersectionTerminalPackage := by
  have h := MONSTER_THEOREM_RANK_TWO_ORBIT_TERMINAL_ROOT
  exact h.primeIntersectionTerminal

end RankTwoOrbitWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.rankTwo_permutationCount_eq_one_or_two
#check @FactorExtrema.Monster.rankTwo_permutationCount_eq_one_iff_primePower
#check @FactorExtrema.Monster.rankTwo_permutationCount_eq_two_iff_squarefree
#check @FactorExtrema.Monster.rankTwo_not_prime
#check @FactorExtrema.Monster.rankTwo_not_primePower_and_squarefree
#check @FactorExtrema.Monster.rankTwo_primePower_or_squarefree
#check @FactorExtrema.Monster.rankTwo_primePower_xor_squarefree
#check @FactorExtrema.Monster.primePower_of_leastPeelPath_eq_greatest
#check @FactorExtrema.Monster.rankTwo_squarefree_leastPeelPath_ne_greatest
#check @FactorExtrema.Monster.rankTwo_squarefree_leastWellFounded_ne_greatest
#check @FactorExtrema.Monster.rankTwo_orderedPrimeFactorization_card_eq_one_or_two
#check @FactorExtrema.Monster.rankTwo_peelPath_card_eq_one_or_two
#check @FactorExtrema.Monster.rankTwo_wellFoundedPeelPath_card_eq_one_or_two
#check @FactorExtrema.Monster.rankTwo_squarefree_peelPath_card_eq_two
#check @FactorExtrema.Monster.rankTwo_squarefree_wellFoundedPeelPath_card_eq_two
#check @FactorExtrema.Monster.rankTwo_primePower_peelPath_card_eq_one
#check @FactorExtrema.Monster.UniversalRankTwoPathOrbitTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_RANK_TWO_PATH_ORBIT_ROOT
#check @FactorExtrema.Monster.MonsterRankTwoOrbitTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_RANK_TWO_ORBIT_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.rankTwo_permutationCount_eq_one_or_two
#print axioms FactorExtrema.Monster.rankTwo_permutationCount_eq_one_iff_primePower
#print axioms FactorExtrema.Monster.rankTwo_permutationCount_eq_two_iff_squarefree
#print axioms FactorExtrema.Monster.rankTwo_not_prime
#print axioms FactorExtrema.Monster.rankTwo_not_primePower_and_squarefree
#print axioms FactorExtrema.Monster.rankTwo_primePower_or_squarefree
#print axioms FactorExtrema.Monster.rankTwo_primePower_xor_squarefree
#print axioms FactorExtrema.Monster.primePower_of_leastPeelPath_eq_greatest
#print axioms FactorExtrema.Monster.rankTwo_squarefree_leastPeelPath_ne_greatest
#print axioms FactorExtrema.Monster.rankTwo_squarefree_leastWellFounded_ne_greatest
#print axioms FactorExtrema.Monster.rankTwo_orderedPrimeFactorization_card_eq_one_or_two
#print axioms FactorExtrema.Monster.rankTwo_peelPath_card_eq_one_or_two
#print axioms FactorExtrema.Monster.rankTwo_wellFoundedPeelPath_card_eq_one_or_two
#print axioms FactorExtrema.Monster.rankTwo_squarefree_peelPath_card_eq_two
#print axioms FactorExtrema.Monster.rankTwo_squarefree_wellFoundedPeelPath_card_eq_two
#print axioms FactorExtrema.Monster.rankTwo_primePower_peelPath_card_eq_one
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_RANK_TWO_PATH_ORBIT_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_RANK_TWO_ORBIT_TERMINAL_ROOT
