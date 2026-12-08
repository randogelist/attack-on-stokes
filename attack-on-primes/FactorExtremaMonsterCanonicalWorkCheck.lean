import FactorExtremaMonsterCanonical

/-!
# Work check for the canonical Monster normal form

This target checks uniqueness of sorted prime factorizations, uniqueness of
sorted peel-path factor/residual data, the `Type`-valued canonical data record,
its proposition-valued `Nonempty` wrapper, the pointwise canonical normal form,
and the zero-input universal canonical root.

Native success is a scoped work pass, not final certification or A-Tier
promotion.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster
namespace CanonicalWorkCheck

example {n : ℕ} {factors : List ℕ}
    (hprod : factors.prod = n)
    (hprime : ∀ p ∈ factors, p.Prime)
    (hsorted : factors.SortedLE) :
    factors = Stripping.ascendingFactors n :=
  sortedPrimeFactorization_eq_ascending hprod hprime hsorted

example {n : ℕ} {factors : List ℕ}
    (hprod : factors.prod = n)
    (hprime : ∀ p ∈ factors, p.Prime)
    (hsorted : factors.SortedGE) :
    factors = Stripping.descendingFactors n :=
  sortedPrimeFactorization_eq_descending hprod hprime hsorted

example {n : ℕ} (left right : PeelPath n)
    (hleft : left.factors.SortedLE)
    (hright : right.factors.SortedLE) :
    left.factors = right.factors ∧
      left.residuals = right.residuals :=
  sortedLE_peelPath_data_unique left right hleft hright

example {n : ℕ} (left right : PeelPath n)
    (hleft : left.factors.SortedGE)
    (hright : right.factors.SortedGE) :
    left.factors = right.factors ∧
      left.residuals = right.residuals :=
  sortedGE_peelPath_data_unique left right hleft hright

example {n : ℕ} (hn : 1 < n) :
    CanonicalMonsterNormalFormData n :=
  canonicalMonsterNormalFormData_of_certificate hn
    (MONSTER_THEOREM_CERTIFICATE hn)

example {n : ℕ} (hn : 1 < n) :
    CanonicalMonsterNormalForm n :=
  MONSTER_THEOREM_CANONICAL_NORMAL_FORM hn

example {n : ℕ} (hn : 1 < n) :
    CanonicalMonsterNormalForm n ↔ ConcreteMonsterCertificate n :=
  CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE hn

example : UniversalCanonicalMonsterTheory :=
  MONSTER_THEOREM_CANONICAL_UNIVERSAL_ROOT

example :
    UniversalCanonicalMonsterTheory ↔
      UniversalConcreteMonsterCertificateTheory :=
  UNIVERSAL_CANONICAL_MONSTER_IFF_CERTIFICATE

end CanonicalWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.primeFactorList_perm_ascending
#check @FactorExtrema.Monster.primeFactorList_perm_descending
#check @FactorExtrema.Monster.sortedPrimeFactorization_eq_ascending
#check @FactorExtrema.Monster.sortedPrimeFactorization_eq_descending
#check @FactorExtrema.Monster.peelPath_factors_eq_ascending
#check @FactorExtrema.Monster.peelPath_residuals_eq_ascending
#check @FactorExtrema.Monster.peelPath_factors_eq_descending
#check @FactorExtrema.Monster.peelPath_residuals_eq_descending
#check @FactorExtrema.Monster.sortedLE_peelPath_data_unique
#check @FactorExtrema.Monster.sortedGE_peelPath_data_unique
#check @FactorExtrema.Monster.CanonicalMonsterNormalFormData
#check @FactorExtrema.Monster.CanonicalMonsterNormalForm
#check @FactorExtrema.Monster.canonicalMonsterNormalFormData_of_certificate
#check @FactorExtrema.Monster.canonicalMonsterNormalForm_of_certificate
#check @FactorExtrema.Monster.MONSTER_THEOREM_CANONICAL_NORMAL_FORM
#check @FactorExtrema.Monster.CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE
#check @FactorExtrema.Monster.UniversalCanonicalMonsterTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_CANONICAL_UNIVERSAL_ROOT
#check @FactorExtrema.Monster.UNIVERSAL_CANONICAL_MONSTER_IFF_CERTIFICATE

#print axioms FactorExtrema.Monster.primeFactorList_perm_ascending
#print axioms FactorExtrema.Monster.primeFactorList_perm_descending
#print axioms FactorExtrema.Monster.sortedPrimeFactorization_eq_ascending
#print axioms FactorExtrema.Monster.sortedPrimeFactorization_eq_descending
#print axioms FactorExtrema.Monster.peelPath_factors_eq_ascending
#print axioms FactorExtrema.Monster.peelPath_residuals_eq_ascending
#print axioms FactorExtrema.Monster.peelPath_factors_eq_descending
#print axioms FactorExtrema.Monster.peelPath_residuals_eq_descending
#print axioms FactorExtrema.Monster.sortedLE_peelPath_data_unique
#print axioms FactorExtrema.Monster.sortedGE_peelPath_data_unique
#print axioms FactorExtrema.Monster.canonicalMonsterNormalFormData_of_certificate
#print axioms FactorExtrema.Monster.canonicalMonsterNormalForm_of_certificate
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_CANONICAL_NORMAL_FORM
#print axioms FactorExtrema.Monster.CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_CANONICAL_UNIVERSAL_ROOT
#print axioms FactorExtrema.Monster.UNIVERSAL_CANONICAL_MONSTER_IFF_CERTIFICATE
