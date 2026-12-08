import FactorExtremaMonsterSharpExtremaV2_uncompiled

/-!
# Uncompiled work check for exact path-count extrema V2

This target forces elaboration of singleton-orbit endpoint equality, the
sorted-both-directions pairwise-equality bridge, least/greatest prime equality,
the exact lower-count characterization, the three transported cardinality
statements, both complete-object uniqueness equivalences, and the terminal root.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace SharpExtremaV2WorkCheck

example {n : ℕ} (hcount : primeFactorPermutationCount n = 1) :
    Stripping.ascendingFactors n = Stripping.descendingFactors n :=
  canonicalFactorLists_eq_of_permutationCount_eq_one_v2 hcount

example {factors : List ℕ}
    (hle : factors.SortedLE) (hge : factors.SortedGE) :
    factors.Pairwise (· = ·) :=
  pairwise_eq_of_sortedLE_sortedGE_v2 hle hge

example {α : Type*} {factors : List α}
    (hPairwise : factors.Pairwise (· = ·))
    {a b : α} (ha : a ∈ factors) (hb : b ∈ factors) : a = b :=
  eq_of_mem_of_mem_of_pairwise_eq_v2 hPairwise ha hb

example {n : ℕ} (hn : 1 < n)
    (hcount : primeFactorPermutationCount n = 1) :
    n.minFac = maxPrimeFactor n :=
  minFac_eq_maxPrimeFactor_of_permutationCount_eq_one_v2 hn hcount

example {n : ℕ} (hn : 1 < n) :
    primeFactorPermutationCount n = 1 ↔ IsPrimePow n :=
  primeFactorPermutationCount_eq_one_iff_primePower_v2 hn

example (n : ℕ) [NeZero n] (hn : 1 < n) :
    Fintype.card (OrderedPrimeFactorization n) = 1 ↔ IsPrimePow n :=
  orderedPrimeFactorization_card_eq_one_iff_primePower_v2 n hn

example (n : ℕ) [NeZero n] (hn : 1 < n) :
    Fintype.card (PeelPath n) = 1 ↔ IsPrimePow n :=
  peelPath_card_eq_one_iff_primePower_v2 n hn

example (n : ℕ) [NeZero n] (hn : 1 < n) :
    Fintype.card (WellFoundedPeelPath n) = 1 ↔ IsPrimePow n :=
  wellFoundedPeelPath_card_eq_one_iff_primePower_v2 n hn

example {n : ℕ} (hn : 1 < n) :
    (∀ left right : PeelPath n, left = right) ↔ IsPrimePow n :=
  all_peelPaths_equal_iff_primePower_v2 hn

example {n : ℕ} (hn : 1 < n) :
    (∀ left right : WellFoundedPeelPath n, left = right) ↔
      IsPrimePow n :=
  all_wellFoundedPeelPaths_equal_iff_primePower_v2 hn

example : UniversalSharpPathCountExtremaTheoryV2 :=
  MONSTER_THEOREM_SHARP_PATH_COUNT_EXTREMA_ROOT_V2

example : MonsterSharpExtremaTerminalPackageV2 :=
  MONSTER_THEOREM_SHARP_EXTREMA_TERMINAL_ROOT_V2

example : MonsterSharpBoundsTerminalPackage := by
  have h := MONSTER_THEOREM_SHARP_EXTREMA_TERMINAL_ROOT_V2
  exact h.sharpBoundsTerminal

end SharpExtremaV2WorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.canonicalFactorLists_eq_of_permutationCount_eq_one_v2
#check @FactorExtrema.Monster.pairwise_eq_of_sortedLE_sortedGE_v2
#check @FactorExtrema.Monster.eq_of_mem_of_mem_of_pairwise_eq_v2
#check @FactorExtrema.Monster.minFac_eq_maxPrimeFactor_of_permutationCount_eq_one_v2
#check @FactorExtrema.Monster.primeFactorPermutationCount_eq_one_iff_primePower_v2
#check @FactorExtrema.Monster.orderedPrimeFactorization_card_eq_one_iff_primePower_v2
#check @FactorExtrema.Monster.peelPath_card_eq_one_iff_primePower_v2
#check @FactorExtrema.Monster.wellFoundedPeelPath_card_eq_one_iff_primePower_v2
#check @FactorExtrema.Monster.all_peelPaths_equal_iff_primePower_v2
#check @FactorExtrema.Monster.all_wellFoundedPeelPaths_equal_iff_primePower_v2
#check @FactorExtrema.Monster.UniversalSharpPathCountExtremaTheoryV2
#check @FactorExtrema.Monster.MONSTER_THEOREM_SHARP_PATH_COUNT_EXTREMA_ROOT_V2
#check @FactorExtrema.Monster.MonsterSharpExtremaTerminalPackageV2
#check @FactorExtrema.Monster.MONSTER_THEOREM_SHARP_EXTREMA_TERMINAL_ROOT_V2

#print axioms FactorExtrema.Monster.canonicalFactorLists_eq_of_permutationCount_eq_one_v2
#print axioms FactorExtrema.Monster.pairwise_eq_of_sortedLE_sortedGE_v2
#print axioms FactorExtrema.Monster.eq_of_mem_of_mem_of_pairwise_eq_v2
#print axioms FactorExtrema.Monster.minFac_eq_maxPrimeFactor_of_permutationCount_eq_one_v2
#print axioms FactorExtrema.Monster.primeFactorPermutationCount_eq_one_iff_primePower_v2
#print axioms FactorExtrema.Monster.orderedPrimeFactorization_card_eq_one_iff_primePower_v2
#print axioms FactorExtrema.Monster.peelPath_card_eq_one_iff_primePower_v2
#print axioms FactorExtrema.Monster.wellFoundedPeelPath_card_eq_one_iff_primePower_v2
#print axioms FactorExtrema.Monster.all_peelPaths_equal_iff_primePower_v2
#print axioms FactorExtrema.Monster.all_wellFoundedPeelPaths_equal_iff_primePower_v2
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_SHARP_PATH_COUNT_EXTREMA_ROOT_V2
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_SHARP_EXTREMA_TERMINAL_ROOT_V2
