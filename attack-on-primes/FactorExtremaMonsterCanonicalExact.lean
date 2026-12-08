import FactorExtremaMonsterCanonical

/-!
# Exact canonical Monster path objects

`FactorExtremaMonsterCanonical` proves uniqueness of the factor and residual
data of monotone peel paths. All remaining fields of `PeelPath` and
`WellFoundedPeelPath` are propositions, so proof irrelevance upgrades data
uniqueness to equality of the complete path objects.

This module records that final extensional step and exposes an exact canonical
universal root. It remains receiver-free and adds no mathematical premise.

Prepared source is not a native work pass or final certification.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster

/-- Two peel paths with equal factor and residual data are equal. All other
fields are proof fields. -/
theorem peelPath_eq_of_data_eq {n : ℕ} {left right : PeelPath n}
    (hFactors : left.factors = right.factors)
    (hResiduals : left.residuals = right.residuals) :
    left = right := by
  cases left
  cases right
  cases hFactors
  cases hResiduals
  rfl

/-- Ascending-sorted peel paths are equal as complete objects. -/
theorem sortedLE_peelPath_unique {n : ℕ} (left right : PeelPath n)
    (hleft : left.factors.SortedLE)
    (hright : right.factors.SortedLE) :
    left = right := by
  rcases sortedLE_peelPath_data_unique left right hleft hright with
    ⟨hFactors, hResiduals⟩
  exact peelPath_eq_of_data_eq hFactors hResiduals

/-- Descending-sorted peel paths are equal as complete objects. -/
theorem sortedGE_peelPath_unique {n : ℕ} (left right : PeelPath n)
    (hleft : left.factors.SortedGE)
    (hright : right.factors.SortedGE) :
    left = right := by
  rcases sortedGE_peelPath_data_unique left right hleft hright with
    ⟨hFactors, hResiduals⟩
  exact peelPath_eq_of_data_eq hFactors hResiduals

/-- Two well-founded peel certificates with the same underlying path are equal.
All additional fields are proofs. -/
theorem wellFoundedPeelPath_eq_of_path_eq {n : ℕ}
    {left right : WellFoundedPeelPath n}
    (hPath : left.path = right.path) :
    left = right := by
  cases left
  cases right
  cases hPath
  rfl

/-- Ascending-sorted well-founded paths are equal as complete objects. -/
theorem sortedLE_wellFoundedPeelPath_unique {n : ℕ}
    (left right : WellFoundedPeelPath n)
    (hleft : left.path.factors.SortedLE)
    (hright : right.path.factors.SortedLE) :
    left = right := by
  apply wellFoundedPeelPath_eq_of_path_eq
  exact sortedLE_peelPath_unique left.path right.path hleft hright

/-- Descending-sorted well-founded paths are equal as complete objects. -/
theorem sortedGE_wellFoundedPeelPath_unique {n : ℕ}
    (left right : WellFoundedPeelPath n)
    (hleft : left.path.factors.SortedGE)
    (hright : right.path.factors.SortedGE) :
    left = right := by
  apply wellFoundedPeelPath_eq_of_path_eq
  exact sortedGE_peelPath_unique left.path right.path hleft hright

/-- The least witness in a canonical normal form is ascending-sorted. -/
theorem CanonicalMonsterNormalForm.least_sorted {n : ℕ}
    (normal : CanonicalMonsterNormalForm n) :
    normal.least.path.factors.SortedLE := by
  rw [normal.least_factors]
  exact Stripping.ascendingFactors_sorted n

/-- The greatest witness in a canonical normal form is descending-sorted. -/
theorem CanonicalMonsterNormalForm.greatest_sorted {n : ℕ}
    (normal : CanonicalMonsterNormalForm n) :
    normal.greatest.path.factors.SortedGE := by
  rw [normal.greatest_factors]
  exact Stripping.descendingFactors_sorted n

/-- Exact canonical normal form: every monotone peel path and every monotone
well-founded peel certificate is equal to the selected canonical object. -/
structure ExactCanonicalMonsterNormalForm (n : ℕ) : Prop where
  canonical : CanonicalMonsterNormalForm n
  ascending_path_unique :
    ∀ path : PeelPath n, path.factors.SortedLE →
      path = canonical.least.path
  descending_path_unique :
    ∀ path : PeelPath n, path.factors.SortedGE →
      path = canonical.greatest.path
  ascending_wellFounded_unique :
    ∀ path : WellFoundedPeelPath n, path.path.factors.SortedLE →
      path = canonical.least
  descending_wellFounded_unique :
    ∀ path : WellFoundedPeelPath n, path.path.factors.SortedGE →
      path = canonical.greatest

/-- Upgrade a canonical data normal form to exact path-object uniqueness. -/
theorem exactCanonicalMonsterNormalForm_of_canonical {n : ℕ}
    (canonical : CanonicalMonsterNormalForm n) :
    ExactCanonicalMonsterNormalForm n := by
  refine {
    canonical := canonical
    ascending_path_unique := ?_
    descending_path_unique := ?_
    ascending_wellFounded_unique := ?_
    descending_wellFounded_unique := ?_
  }
  · intro path hsorted
    exact sortedLE_peelPath_unique path canonical.least.path
      hsorted canonical.least_sorted
  · intro path hsorted
    exact sortedGE_peelPath_unique path canonical.greatest.path
      hsorted canonical.greatest_sorted
  · intro path hsorted
    exact sortedLE_wellFoundedPeelPath_unique path canonical.least
      hsorted canonical.least_sorted
  · intro path hsorted
    exact sortedGE_wellFoundedPeelPath_unique path canonical.greatest
      hsorted canonical.greatest_sorted

/-- Exact pointwise canonical Monster normal form. -/
theorem MONSTER_THEOREM_EXACT_CANONICAL_NORMAL_FORM {n : ℕ}
    (hn : 1 < n) :
    ExactCanonicalMonsterNormalForm n :=
  exactCanonicalMonsterNormalForm_of_canonical
    (MONSTER_THEOREM_CANONICAL_NORMAL_FORM hn)

/-- Exact path uniqueness adds no assumption to the canonical data normal
form. -/
theorem EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CANONICAL {n : ℕ} :
    ExactCanonicalMonsterNormalForm n ↔ CanonicalMonsterNormalForm n := by
  constructor
  · intro h
    exact h.canonical
  · intro h
    exact exactCanonicalMonsterNormalForm_of_canonical h

/-- Zero-input universal exact canonical Monster theory. -/
def UniversalExactCanonicalMonsterTheory : Prop :=
  ∀ n : ℕ, 1 < n → ExactCanonicalMonsterNormalForm n

/-- Universal exact canonical root. -/
theorem MONSTER_THEOREM_EXACT_CANONICAL_UNIVERSAL_ROOT :
    UniversalExactCanonicalMonsterTheory := by
  intro n hn
  exact MONSTER_THEOREM_EXACT_CANONICAL_NORMAL_FORM hn

/-- Universal exact object uniqueness adds no assumption beyond universal
canonical data uniqueness. -/
theorem UNIVERSAL_EXACT_CANONICAL_MONSTER_IFF_CANONICAL :
    UniversalExactCanonicalMonsterTheory ↔
      UniversalCanonicalMonsterTheory := by
  constructor
  · intro h n hn
    exact (h n hn).canonical
  · intro h n hn
    exact exactCanonicalMonsterNormalForm_of_canonical (h n hn)

end Monster
end FactorExtrema
