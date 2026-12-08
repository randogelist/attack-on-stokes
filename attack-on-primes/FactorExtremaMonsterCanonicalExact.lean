import FactorExtremaMonsterCanonical

/-!
# Exact canonical Monster path objects

`FactorExtremaMonsterCanonical` proves uniqueness of the factor and residual
data of monotone peel paths. All remaining fields of `PeelPath` and
`WellFoundedPeelPath` are propositions, so proof irrelevance upgrades data
uniqueness to equality of the complete path objects.

The path-bearing exact record lives in `Type`; the public exact theorem is its
`Nonempty` proposition. The module remains receiver-free and adds no
mathematical premise.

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

/-- The least witness in canonical data is ascending-sorted. -/
theorem CanonicalMonsterNormalFormData.least_sorted {n : ℕ}
    (normal : CanonicalMonsterNormalFormData n) :
    normal.least.path.factors.SortedLE := by
  rw [normal.least_factors]
  exact Stripping.ascendingFactors_sorted n

/-- The greatest witness in canonical data is descending-sorted. -/
theorem CanonicalMonsterNormalFormData.greatest_sorted {n : ℕ}
    (normal : CanonicalMonsterNormalFormData n) :
    normal.greatest.path.factors.SortedGE := by
  rw [normal.greatest_factors]
  exact Stripping.descendingFactors_sorted n

/-- Data record asserting exact uniqueness of every monotone peel path and
well-founded peel certificate. It lives in `Type` because it stores canonical
path objects. -/
structure ExactCanonicalMonsterNormalFormData (n : ℕ) where
  canonical : CanonicalMonsterNormalFormData n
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

/-- Proposition-valued exact canonical normal form. -/
def ExactCanonicalMonsterNormalForm (n : ℕ) : Prop :=
  Nonempty (ExactCanonicalMonsterNormalFormData n)

/-- Upgrade canonical data to exact path-object uniqueness. -/
def exactCanonicalMonsterNormalFormData_of_canonical {n : ℕ}
    (canonical : CanonicalMonsterNormalFormData n) :
    ExactCanonicalMonsterNormalFormData n where
  canonical := canonical
  ascending_path_unique := by
    intro path hsorted
    exact sortedLE_peelPath_unique path canonical.least.path
      hsorted canonical.least_sorted
  descending_path_unique := by
    intro path hsorted
    exact sortedGE_peelPath_unique path canonical.greatest.path
      hsorted canonical.greatest_sorted
  ascending_wellFounded_unique := by
    intro path hsorted
    exact sortedLE_wellFoundedPeelPath_unique path canonical.least
      hsorted canonical.least_sorted
  descending_wellFounded_unique := by
    intro path hsorted
    exact sortedGE_wellFoundedPeelPath_unique path canonical.greatest
      hsorted canonical.greatest_sorted

/-- Upgrade a canonical proposition to the exact canonical proposition. -/
theorem exactCanonicalMonsterNormalForm_of_canonical {n : ℕ}
    (canonical : CanonicalMonsterNormalForm n) :
    ExactCanonicalMonsterNormalForm n := by
  change Nonempty (CanonicalMonsterNormalFormData n) at canonical
  rcases canonical with ⟨data⟩
  show Nonempty (ExactCanonicalMonsterNormalFormData n)
  exact ⟨exactCanonicalMonsterNormalFormData_of_canonical data⟩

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
  change Nonempty (ExactCanonicalMonsterNormalFormData n) ↔
    Nonempty (CanonicalMonsterNormalFormData n)
  constructor
  · intro h
    rcases h with ⟨data⟩
    exact ⟨data.canonical⟩
  · intro h
    rcases h with ⟨data⟩
    exact ⟨exactCanonicalMonsterNormalFormData_of_canonical data⟩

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
    exact (EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CANONICAL).mp (h n hn)
  · intro h n hn
    exact (EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CANONICAL).mpr (h n hn)

end Monster
end FactorExtrema
