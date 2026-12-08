import FactorExtremaMonsterMultinomial_uncompiled
import Mathlib.Data.List.Count
import Mathlib.Data.List.Dedup

/-!
# Distinct-permutation recurrence behind the multinomial bridge

The sole open Monster counting bridge is not specific to primes.  It is an
instance of the generic theorem that the number of distinct permutations of a
list equals the multinomial coefficient of its associated multiset.

This module isolates a still narrower sufficient statement.  For any symbol
`a` occurring in a list `l`, distinct permutations should decompose by:

1. choosing the `l.count a` positions occupied by `a`;
2. choosing a distinct permutation of the list obtained by filtering out all
   copies of `a`.

The resulting recurrence is exactly parallel to
`Multiset.countPerms_filter_ne`, which Mathlib already proves.  Strong induction
on list length therefore reduces the full distinct-permutation theorem, and
hence `MultinomialEnumerationBridge`, to this one positional decomposition.

No inhabitant of the recurrence is postulated here.  The filename is marked
`_uncompiled`; prepared source is not a native work pass, final certification,
database admission, published binary, or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster

/-- Cardinality of the deduplicated list of all permutations. -/
def distinctPermutationCount {α : Type*} [DecidableEq α]
    (l : List α) : ℕ :=
  l.permutations.toFinset.card

/-- Generic distinct-permutation theorem for one alphabet. -/
def DistinctPermutationCountTheorem
    (α : Type*) [DecidableEq α] : Prop :=
  ∀ l : List α,
    distinctPermutationCount l =
      (↑l : Multiset α).countPerms

/-- Positional filter recurrence.  This is the one generic combinatorial bridge
remaining after the arithmetic recursion has already been supplied by
`Multiset.countPerms_filter_ne`. -/
def DistinctPermutationFilterRecurrence
    (α : Type*) [DecidableEq α] : Prop :=
  ∀ (a : α) (l : List α), a ∈ l →
    distinctPermutationCount l =
      l.length.choose (l.count a) *
        distinctPermutationCount (l.filter (a ≠ ·))

/-- Filtering out the head symbol strictly lowers list length. -/
theorem filter_ne_head_length_lt {α : Type*} [DecidableEq α]
    (a : α) (tail : List α) :
    ((a :: tail).filter (a ≠ ·)).length <
      (a :: tail).length := by
  have hle : (tail.filter (a ≠ ·)).length ≤ tail.length :=
    List.filter_sublist.length_le
  simpa using Nat.lt_succ_of_le hle

/-- The positional filter recurrence implies the complete generic
multinomial-count theorem. -/
theorem distinctPermutationCountTheorem_of_filterRecurrence
    {α : Type*} [DecidableEq α]
    (recurrence : DistinctPermutationFilterRecurrence α) :
    DistinctPermutationCountTheorem α := by
  intro l
  have main :
      ∀ n : ℕ, ∀ l : List α, l.length = n →
        distinctPermutationCount l =
          (↑l : Multiset α).countPerms := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro l hlength
        cases l with
        | nil =>
            simp [distinctPermutationCount, Multiset.countPerms_zero]
        | cons a tail =>
            have hlt :
                ((a :: tail).filter (a ≠ ·)).length < n := by
              rw [← hlength]
              exact filter_ne_head_length_lt a tail
            have hfiltered :=
              ih ((a :: tail).filter (a ≠ ·)).length hlt
                ((a :: tail).filter (a ≠ ·)) rfl
            calc
              distinctPermutationCount (a :: tail) =
                  (a :: tail).length.choose ((a :: tail).count a) *
                    distinctPermutationCount
                      ((a :: tail).filter (a ≠ ·)) :=
                recurrence a (a :: tail) (by simp)
              _ = (a :: tail).length.choose ((a :: tail).count a) *
                    (↑((a :: tail).filter (a ≠ ·)) :
                      Multiset α).countPerms := by
                rw [hfiltered]
              _ = (↑(a :: tail) : Multiset α).countPerms := by
                symm
                simpa using
                  (Multiset.countPerms_filter_ne a
                    (↑(a :: tail) : Multiset α))
  exact main l.length l rfl

/-- The generic theorem over natural-number lists supplies the exact Monster
enumeration bridge. -/
theorem multinomialEnumerationBridge_of_distinctPermutationCountTheorem
    (generic : DistinctPermutationCountTheorem ℕ) :
    MultinomialEnumerationBridge := by
  intro n
  calc
    primeFactorPermutationCount n =
        distinctPermutationCount (Stripping.ascendingFactors n) := rfl
    _ = (↑(Stripping.ascendingFactors n) :
          Multiset ℕ).countPerms :=
      generic (Stripping.ascendingFactors n)
    _ = primeFactorMultinomialCount n :=
      (primeFactorMultinomialCount_eq_countPerms n).symm

/-- The positional recurrence over natural-number lists is sufficient to close
the open general Monster counting bridge. -/
theorem multinomialEnumerationBridge_of_filterRecurrence
    (recurrence : DistinctPermutationFilterRecurrence ℕ) :
    MultinomialEnumerationBridge :=
  multinomialEnumerationBridge_of_distinctPermutationCountTheorem
    (distinctPermutationCountTheorem_of_filterRecurrence recurrence)

/-- Exact reduction statement: the positional recurrence closes the universal
multinomial path-count package. -/
theorem MONSTER_THEOREM_MULTINOMIAL_FROM_FILTER_RECURRENCE
    (recurrence : DistinctPermutationFilterRecurrence ℕ) :
    UniversalMultinomialPermutationCountTheory :=
  MONSTER_THEOREM_MULTINOMIAL_COUNT_FROM_BRIDGE
    (multinomialEnumerationBridge_of_filterRecurrence recurrence)

/-- Conditional terminal package exposing the smallest currently isolated
bridge rather than assuming the final Monster enumeration statement directly. -/
structure MonsterDistinctPermutationRecurrencePackage : Prop where
  extremalCountTerminal : MonsterExtremalCountTerminalPackage
  filterRecurrence : DistinctPermutationFilterRecurrence ℕ
  genericCount : DistinctPermutationCountTheorem ℕ
  monsterEnumerationBridge : MultinomialEnumerationBridge
  universalMultinomialCount : UniversalMultinomialPermutationCountTheory

/-- Assemble the recurrence-level conditional package. -/
theorem MONSTER_THEOREM_DISTINCT_PERMUTATION_RECURRENCE_ROOT
    (recurrence : DistinctPermutationFilterRecurrence ℕ) :
    MonsterDistinctPermutationRecurrencePackage where
  extremalCountTerminal := MONSTER_THEOREM_EXTREMAL_COUNT_TERMINAL_ROOT
  filterRecurrence := recurrence
  genericCount :=
    distinctPermutationCountTheorem_of_filterRecurrence recurrence
  monsterEnumerationBridge :=
    multinomialEnumerationBridge_of_filterRecurrence recurrence
  universalMultinomialCount :=
    MONSTER_THEOREM_MULTINOMIAL_FROM_FILTER_RECURRENCE recurrence

end Monster
end FactorExtrema
