import FactorExtremaMonsterDistinctPermutationRecurrence_uncompiled
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Position-mask reduction of the distinct-permutation recurrence

The remaining choose-positions recurrence has two conceptually separate parts:

1. the finite type of `k` selected positions among `n` positions has cardinality
   `n.choose k`;
2. a distinct permutation of `l` is exactly a selected-position mask for all
   copies of one occurring symbol `a`, together with a distinct permutation of
   `l.filter (a ≠ ·)`.

The first part is proved here unconditionally using
`Finset.card_powersetCard`.  The second part is isolated as the explicit
structural proposition `DistinctPermutationMaskEquivBridge`.  From that single
bijection, finite-cardinality transport proves the filter recurrence, and the
previous strong-induction layer closes the full Monster multinomial count.

No inhabitant of the mask equivalence is declared.  The filename is marked
`_uncompiled`; prepared source is not a native work pass, final certification,
database admission, published binary, or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster

/-- Finite subtype of distinct list permutations. -/
def DistinctPermutationOrbit {α : Type*} [DecidableEq α]
    (l : List α) :=
  ↥(l.permutations.toFinset)

/-- Finite subtype of `k` selected positions among `n` positions. -/
def PositionMask (n k : ℕ) :=
  ↥((Finset.univ : Finset (Fin n)).powersetCard k)

/-- The distinct-permutation subtype has the cardinality used by
`distinctPermutationCount`. -/
theorem distinctPermutationOrbit_card_eq_count
    {α : Type*} [DecidableEq α] (l : List α) :
    Fintype.card (DistinctPermutationOrbit l) =
      distinctPermutationCount l := by
  simpa [DistinctPermutationOrbit, distinctPermutationCount] using
    (Fintype.card_coe (l.permutations.toFinset))

/-- Exact cardinality of the position-mask type. -/
theorem positionMask_card_eq_choose (n k : ℕ) :
    Fintype.card (PositionMask n k) = n.choose k := by
  calc
    Fintype.card (PositionMask n k) =
        ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
      Fintype.card_coe _
    _ = ((Finset.univ : Finset (Fin n)).card).choose k :=
      Finset.card_powersetCard k _
    _ = n.choose k := by simp

/-- The exact structural bijection still required at the list level.

For every symbol `a` occurring in `l`, a distinct permutation of `l` is to be
encoded by the positions occupied by `a` and a distinct permutation of the
list obtained after removing all copies of `a`. -/
def DistinctPermutationMaskEquivBridge
    (α : Type*) [DecidableEq α] : Prop :=
  ∀ (a : α) (l : List α), a ∈ l →
    Nonempty
      (DistinctPermutationOrbit l ≃
        PositionMask l.length (l.count a) ×
          DistinctPermutationOrbit (l.filter (a ≠ ·)))

/-- The mask equivalence implies the choose-positions filter recurrence by
finite-cardinality transport. -/
theorem distinctPermutationFilterRecurrence_of_maskEquiv
    {α : Type*} [DecidableEq α]
    (bridge : DistinctPermutationMaskEquivBridge α) :
    DistinctPermutationFilterRecurrence α := by
  intro a l ha
  rcases bridge a l ha with ⟨equiv⟩
  calc
    distinctPermutationCount l =
        Fintype.card (DistinctPermutationOrbit l) :=
      (distinctPermutationOrbit_card_eq_count l).symm
    _ = Fintype.card
        (PositionMask l.length (l.count a) ×
          DistinctPermutationOrbit (l.filter (a ≠ ·))) :=
      Fintype.card_congr equiv
    _ = Fintype.card (PositionMask l.length (l.count a)) *
        Fintype.card
          (DistinctPermutationOrbit (l.filter (a ≠ ·))) :=
      Fintype.card_prod _ _
    _ = l.length.choose (l.count a) *
        distinctPermutationCount (l.filter (a ≠ ·)) := by
      rw [positionMask_card_eq_choose,
        distinctPermutationOrbit_card_eq_count]

/-- The mask equivalence closes the generic distinct-permutation theorem. -/
theorem distinctPermutationCountTheorem_of_maskEquiv
    {α : Type*} [DecidableEq α]
    (bridge : DistinctPermutationMaskEquivBridge α) :
    DistinctPermutationCountTheorem α :=
  distinctPermutationCountTheorem_of_filterRecurrence
    (distinctPermutationFilterRecurrence_of_maskEquiv bridge)

/-- Natural-number mask decomposition closes the Monster enumeration bridge. -/
theorem multinomialEnumerationBridge_of_maskEquiv
    (bridge : DistinctPermutationMaskEquivBridge ℕ) :
    MultinomialEnumerationBridge :=
  multinomialEnumerationBridge_of_filterRecurrence
    (distinctPermutationFilterRecurrence_of_maskEquiv bridge)

/-- Natural-number mask decomposition closes the universal multinomial path
count. -/
theorem MONSTER_THEOREM_MULTINOMIAL_FROM_MASK_EQUIV
    (bridge : DistinctPermutationMaskEquivBridge ℕ) :
    UniversalMultinomialPermutationCountTheory :=
  MONSTER_THEOREM_MULTINOMIAL_FROM_FILTER_RECURRENCE
    (distinctPermutationFilterRecurrence_of_maskEquiv bridge)

/-- Conditional terminal package exposing the concrete mask bijection as the
smallest currently isolated bridge. -/
structure MonsterPermutationMaskPackage : Prop where
  extremalCountTerminal : MonsterExtremalCountTerminalPackage
  maskEquiv : DistinctPermutationMaskEquivBridge ℕ
  filterRecurrence : DistinctPermutationFilterRecurrence ℕ
  genericCount : DistinctPermutationCountTheorem ℕ
  monsterEnumerationBridge : MultinomialEnumerationBridge
  universalMultinomialCount : UniversalMultinomialPermutationCountTheory

/-- Assemble the mask-level conditional package. -/
theorem MONSTER_THEOREM_PERMUTATION_MASK_ROOT
    (bridge : DistinctPermutationMaskEquivBridge ℕ) :
    MonsterPermutationMaskPackage where
  extremalCountTerminal := MONSTER_THEOREM_EXTREMAL_COUNT_TERMINAL_ROOT
  maskEquiv := bridge
  filterRecurrence :=
    distinctPermutationFilterRecurrence_of_maskEquiv bridge
  genericCount := distinctPermutationCountTheorem_of_maskEquiv bridge
  monsterEnumerationBridge :=
    multinomialEnumerationBridge_of_maskEquiv bridge
  universalMultinomialCount :=
    MONSTER_THEOREM_MULTINOMIAL_FROM_MASK_EQUIV bridge

end Monster
end FactorExtrema
