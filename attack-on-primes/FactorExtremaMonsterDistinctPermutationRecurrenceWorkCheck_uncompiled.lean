import FactorExtremaMonsterDistinctPermutationRecurrence_uncompiled

/-!
# Uncompiled work check for the distinct-permutation recurrence reduction

This target forces elaboration of the generic count and recurrence statements,
the strict filter-length decrease, the strong-induction reduction to
`Multiset.countPerms`, the specialization to the Monster enumeration bridge,
and the recurrence-level conditional terminal package.

No recurrence inhabitant is introduced.  The filename is deliberately marked
`_uncompiled`; no native Lean or Lake execution has been performed.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster
namespace DistinctPermutationRecurrenceWorkCheck

example {α : Type*} [DecidableEq α] (l : List α) : ℕ :=
  distinctPermutationCount l

example {α : Type*} [DecidableEq α]
    (a : α) (tail : List α) :
    ((a :: tail).filter (a ≠ ·)).length <
      (a :: tail).length :=
  filter_ne_head_length_lt a tail

example {α : Type*} [DecidableEq α]
    (recurrence : DistinctPermutationFilterRecurrence α) :
    DistinctPermutationCountTheorem α :=
  distinctPermutationCountTheorem_of_filterRecurrence recurrence

example (generic : DistinctPermutationCountTheorem ℕ) :
    MultinomialEnumerationBridge :=
  multinomialEnumerationBridge_of_distinctPermutationCountTheorem generic

example (recurrence : DistinctPermutationFilterRecurrence ℕ) :
    MultinomialEnumerationBridge :=
  multinomialEnumerationBridge_of_filterRecurrence recurrence

example (recurrence : DistinctPermutationFilterRecurrence ℕ) :
    UniversalMultinomialPermutationCountTheory :=
  MONSTER_THEOREM_MULTINOMIAL_FROM_FILTER_RECURRENCE recurrence

example (recurrence : DistinctPermutationFilterRecurrence ℕ) :
    MonsterDistinctPermutationRecurrencePackage :=
  MONSTER_THEOREM_DISTINCT_PERMUTATION_RECURRENCE_ROOT recurrence

example (recurrence : DistinctPermutationFilterRecurrence ℕ) :
    MonsterExtremalCountTerminalPackage := by
  have h := MONSTER_THEOREM_DISTINCT_PERMUTATION_RECURRENCE_ROOT recurrence
  exact h.extremalCountTerminal

end DistinctPermutationRecurrenceWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.distinctPermutationCount
#check @FactorExtrema.Monster.DistinctPermutationCountTheorem
#check @FactorExtrema.Monster.DistinctPermutationFilterRecurrence
#check @FactorExtrema.Monster.filter_ne_head_length_lt
#check @FactorExtrema.Monster.distinctPermutationCountTheorem_of_filterRecurrence
#check @FactorExtrema.Monster.multinomialEnumerationBridge_of_distinctPermutationCountTheorem
#check @FactorExtrema.Monster.multinomialEnumerationBridge_of_filterRecurrence
#check @FactorExtrema.Monster.MONSTER_THEOREM_MULTINOMIAL_FROM_FILTER_RECURRENCE
#check @FactorExtrema.Monster.MonsterDistinctPermutationRecurrencePackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_DISTINCT_PERMUTATION_RECURRENCE_ROOT

#print axioms FactorExtrema.Monster.filter_ne_head_length_lt
#print axioms FactorExtrema.Monster.distinctPermutationCountTheorem_of_filterRecurrence
#print axioms FactorExtrema.Monster.multinomialEnumerationBridge_of_distinctPermutationCountTheorem
#print axioms FactorExtrema.Monster.multinomialEnumerationBridge_of_filterRecurrence
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_MULTINOMIAL_FROM_FILTER_RECURRENCE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_DISTINCT_PERMUTATION_RECURRENCE_ROOT
