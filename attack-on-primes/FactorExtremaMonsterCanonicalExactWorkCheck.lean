import FactorExtremaMonsterCanonicalExact

/-!
# Work check for exact canonical Monster path objects

This target checks path extensionality, uniqueness of monotone peel paths and
well-founded paths, the pointwise exact normal form, and its universal root.

Native success is a scoped work pass, not final certification or A-Tier
promotion.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster
namespace CanonicalExactWorkCheck

example {n : ℕ} (left right : PeelPath n)
    (hleft : left.factors.SortedLE)
    (hright : right.factors.SortedLE) :
    left = right :=
  sortedLE_peelPath_unique left right hleft hright

example {n : ℕ} (left right : PeelPath n)
    (hleft : left.factors.SortedGE)
    (hright : right.factors.SortedGE) :
    left = right :=
  sortedGE_peelPath_unique left right hleft hright

example {n : ℕ} (left right : WellFoundedPeelPath n)
    (hleft : left.path.factors.SortedLE)
    (hright : right.path.factors.SortedLE) :
    left = right :=
  sortedLE_wellFoundedPeelPath_unique left right hleft hright

example {n : ℕ} (left right : WellFoundedPeelPath n)
    (hleft : left.path.factors.SortedGE)
    (hright : right.path.factors.SortedGE) :
    left = right :=
  sortedGE_wellFoundedPeelPath_unique left right hleft hright

example {n : ℕ} (hn : 1 < n) :
    ExactCanonicalMonsterNormalForm n :=
  MONSTER_THEOREM_EXACT_CANONICAL_NORMAL_FORM hn

example {n : ℕ} :
    ExactCanonicalMonsterNormalForm n ↔ CanonicalMonsterNormalForm n :=
  EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CANONICAL

example : UniversalExactCanonicalMonsterTheory :=
  MONSTER_THEOREM_EXACT_CANONICAL_UNIVERSAL_ROOT

example :
    UniversalExactCanonicalMonsterTheory ↔
      UniversalCanonicalMonsterTheory :=
  UNIVERSAL_EXACT_CANONICAL_MONSTER_IFF_CANONICAL

end CanonicalExactWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.peelPath_eq_of_data_eq
#check @FactorExtrema.Monster.sortedLE_peelPath_unique
#check @FactorExtrema.Monster.sortedGE_peelPath_unique
#check @FactorExtrema.Monster.wellFoundedPeelPath_eq_of_path_eq
#check @FactorExtrema.Monster.sortedLE_wellFoundedPeelPath_unique
#check @FactorExtrema.Monster.sortedGE_wellFoundedPeelPath_unique
#check @FactorExtrema.Monster.CanonicalMonsterNormalForm.least_sorted
#check @FactorExtrema.Monster.CanonicalMonsterNormalForm.greatest_sorted
#check @FactorExtrema.Monster.ExactCanonicalMonsterNormalForm
#check @FactorExtrema.Monster.exactCanonicalMonsterNormalForm_of_canonical
#check @FactorExtrema.Monster.MONSTER_THEOREM_EXACT_CANONICAL_NORMAL_FORM
#check @FactorExtrema.Monster.EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CANONICAL
#check @FactorExtrema.Monster.UniversalExactCanonicalMonsterTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_EXACT_CANONICAL_UNIVERSAL_ROOT
#check @FactorExtrema.Monster.UNIVERSAL_EXACT_CANONICAL_MONSTER_IFF_CANONICAL

#print axioms FactorExtrema.Monster.peelPath_eq_of_data_eq
#print axioms FactorExtrema.Monster.sortedLE_peelPath_unique
#print axioms FactorExtrema.Monster.sortedGE_peelPath_unique
#print axioms FactorExtrema.Monster.wellFoundedPeelPath_eq_of_path_eq
#print axioms FactorExtrema.Monster.sortedLE_wellFoundedPeelPath_unique
#print axioms FactorExtrema.Monster.sortedGE_wellFoundedPeelPath_unique
#print axioms FactorExtrema.Monster.CanonicalMonsterNormalForm.least_sorted
#print axioms FactorExtrema.Monster.CanonicalMonsterNormalForm.greatest_sorted
#print axioms FactorExtrema.Monster.exactCanonicalMonsterNormalForm_of_canonical
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_EXACT_CANONICAL_NORMAL_FORM
#print axioms FactorExtrema.Monster.EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CANONICAL
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_EXACT_CANONICAL_UNIVERSAL_ROOT
#print axioms FactorExtrema.Monster.UNIVERSAL_EXACT_CANONICAL_MONSTER_IFF_CANONICAL
