import FactorExtremaMonsterPrimePowerCount_uncompiled

/-!
# Uncompiled work check for the exact prime-power path count

This target forces elaboration of constant-replicate uniqueness, the canonical
prime-power factor form, singleton finite orbit, complete path-object
uniqueness, all three cardinality-one statements, both universal roots, and the
extremal-count terminal capstone.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster
namespace PrimePowerCountWorkCheck

example {α : Type*} {factors : List α} {k : ℕ} {a : α}
    (hperm : List.Perm factors (List.replicate k a)) :
    factors = List.replicate k a :=
  eq_replicate_of_perm_replicate hperm

example {n : ℕ} (hn : IsPrimePow n) :
    ∃ (p k : ℕ), p.Prime ∧ 0 < k ∧
      Stripping.ascendingFactors n = List.replicate k p :=
  primePower_ascendingFactors_eq_replicate hn

example {n : ℕ} (hn : IsPrimePow n)
    {factors : List ℕ}
    (hperm : List.Perm factors (Stripping.ascendingFactors n)) :
    factors = Stripping.ascendingFactors n :=
  primePower_factor_order_unique hn hperm

example {n : ℕ} (hn : IsPrimePow n) :
    primeFactorPermutationFinset n =
      {Stripping.ascendingFactors n} :=
  primePower_primeFactorPermutationFinset_eq_singleton hn

example {n : ℕ} (hn : IsPrimePow n) :
    primeFactorPermutationCount n = 1 :=
  primePower_primeFactorPermutationCount_eq_one hn

example {n : ℕ} (hn : IsPrimePow n)
    (left right : PeelPath n) : left = right :=
  primePower_peelPath_unique hn left right

example {n : ℕ} (hn : IsPrimePow n)
    (left right : WellFoundedPeelPath n) : left = right :=
  primePower_wellFoundedPeelPath_unique hn left right

example (n : ℕ) [NeZero n] (hn : IsPrimePow n) :
    Fintype.card (OrderedPrimeFactorization n) = 1 :=
  primePower_orderedPrimeFactorization_card_eq_one n hn

example (n : ℕ) [NeZero n] (hn : IsPrimePow n) :
    Fintype.card (PeelPath n) = 1 :=
  primePower_peelPath_card_eq_one n hn

example (n : ℕ) [NeZero n] (hn : IsPrimePow n) :
    Fintype.card (WellFoundedPeelPath n) = 1 :=
  primePower_wellFoundedPeelPath_card_eq_one n hn

example (n : ℕ) [NeZero n] (hn : IsPrimePow n) :
    Fintype.card (OrderedPrimeFactorization n) = 1 ∧
    Fintype.card (PeelPath n) = 1 ∧
    Fintype.card (WellFoundedPeelPath n) = 1 :=
  PRIME_POWER_PATH_CARDINALITY_TRIPLE n hn

example : UniversalPrimePowerPermutationCountTheory :=
  MONSTER_THEOREM_PRIME_POWER_COUNT_ROOT

example : UniversalPrimePowerPathUniquenessTheory :=
  MONSTER_THEOREM_PRIME_POWER_PATH_UNIQUENESS_ROOT

example : MonsterExtremalCountTerminalPackage :=
  MONSTER_THEOREM_EXTREMAL_COUNT_TERMINAL_ROOT

example : MonsterSquarefreeCountTerminalPackage := by
  have h := MONSTER_THEOREM_EXTREMAL_COUNT_TERMINAL_ROOT
  exact h.squarefreeTerminal

end PrimePowerCountWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.eq_replicate_of_perm_replicate
#check @FactorExtrema.Monster.primePower_ascendingFactors_eq_replicate
#check @FactorExtrema.Monster.primePower_factor_order_unique
#check @FactorExtrema.Monster.primePower_primeFactorPermutationFinset_eq_singleton
#check @FactorExtrema.Monster.primePower_primeFactorPermutationCount_eq_one
#check @FactorExtrema.Monster.primePower_peelPath_unique
#check @FactorExtrema.Monster.primePower_wellFoundedPeelPath_unique
#check @FactorExtrema.Monster.primePower_orderedPrimeFactorization_card_eq_one
#check @FactorExtrema.Monster.primePower_peelPath_card_eq_one
#check @FactorExtrema.Monster.primePower_wellFoundedPeelPath_card_eq_one
#check @FactorExtrema.Monster.PRIME_POWER_PATH_CARDINALITY_TRIPLE
#check @FactorExtrema.Monster.UniversalPrimePowerPermutationCountTheory
#check @FactorExtrema.Monster.UniversalPrimePowerPathUniquenessTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_PRIME_POWER_COUNT_ROOT
#check @FactorExtrema.Monster.MONSTER_THEOREM_PRIME_POWER_PATH_UNIQUENESS_ROOT
#check @FactorExtrema.Monster.MonsterExtremalCountTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_EXTREMAL_COUNT_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.eq_replicate_of_perm_replicate
#print axioms FactorExtrema.Monster.primePower_ascendingFactors_eq_replicate
#print axioms FactorExtrema.Monster.primePower_factor_order_unique
#print axioms FactorExtrema.Monster.primePower_primeFactorPermutationFinset_eq_singleton
#print axioms FactorExtrema.Monster.primePower_primeFactorPermutationCount_eq_one
#print axioms FactorExtrema.Monster.primePower_peelPath_unique
#print axioms FactorExtrema.Monster.primePower_wellFoundedPeelPath_unique
#print axioms FactorExtrema.Monster.primePower_orderedPrimeFactorization_card_eq_one
#print axioms FactorExtrema.Monster.primePower_peelPath_card_eq_one
#print axioms FactorExtrema.Monster.primePower_wellFoundedPeelPath_card_eq_one
#print axioms FactorExtrema.Monster.PRIME_POWER_PATH_CARDINALITY_TRIPLE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_PRIME_POWER_COUNT_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_PRIME_POWER_PATH_UNIQUENESS_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_EXTREMAL_COUNT_TERMINAL_ROOT
