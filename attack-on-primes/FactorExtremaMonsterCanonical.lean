import FactorExtremaMonsterUniversal

/-!
# Canonical normal form for the factor-extrema Monster theorem

The direct Monster theorem already supplies strict least-prime-first and
greatest-prime-first peeling paths. This module proves that their factor and
residual data are canonical:

* every prime list with product `n` is a permutation of the standard ascending
  prime-factor list;
* a nondecreasing prime factorization is exactly `ascendingFactors n`;
* a nonincreasing prime factorization is exactly `descendingFactors n`;
* consequently, every sorted `PeelPath n` has the same factor and residual data
  as the corresponding canonical path.

The path-bearing record lives in `Type`; the public theorem proposition is its
`Nonempty` wrapper. This avoids projecting data out of `Prop` while preserving
an assumption-free proposition-valued theorem surface.

Prepared source is not a native work pass or final certification.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster

/-- Any prime list whose product is `n` carries exactly the standard prime
factor multiset. -/
theorem primeFactorList_perm_ascending {n : ℕ} {factors : List ℕ}
    (hprod : factors.prod = n)
    (hprime : ∀ p ∈ factors, p.Prime) :
    List.Perm factors (Stripping.ascendingFactors n) := by
  simpa [Stripping.ascendingFactors] using
    (Nat.primeFactorsList_unique hprod hprime)

/-- The same prime list is a permutation of the descending canonical list. -/
theorem primeFactorList_perm_descending {n : ℕ} {factors : List ℕ}
    (hprod : factors.prod = n)
    (hprime : ∀ p ∈ factors, p.Prime) :
    List.Perm factors (Stripping.descendingFactors n) := by
  exact (primeFactorList_perm_ascending hprod hprime).trans
    (Stripping.descendingFactors_perm_ascending n).symm

/-- A sorted nondecreasing prime factorization is uniquely the canonical
ascending factor list. -/
theorem sortedPrimeFactorization_eq_ascending {n : ℕ}
    {factors : List ℕ}
    (hprod : factors.prod = n)
    (hprime : ∀ p ∈ factors, p.Prime)
    (hsorted : factors.SortedLE) :
    factors = Stripping.ascendingFactors n := by
  exact List.Perm.eq_of_sortedLE hsorted
    (Stripping.ascendingFactors_sorted n)
    (primeFactorList_perm_ascending hprod hprime)

/-- A sorted nonincreasing prime factorization is uniquely the canonical
descending factor list. -/
theorem sortedPrimeFactorization_eq_descending {n : ℕ}
    {factors : List ℕ}
    (hprod : factors.prod = n)
    (hprime : ∀ p ∈ factors, p.Prime)
    (hsorted : factors.SortedGE) :
    factors = Stripping.descendingFactors n := by
  exact List.Perm.eq_of_sortedGE hsorted
    (Stripping.descendingFactors_sorted n)
    (primeFactorList_perm_descending hprod hprime)

/-- The factor data of any nondecreasing peel path are canonical. -/
theorem peelPath_factors_eq_ascending {n : ℕ} (path : PeelPath n)
    (hsorted : path.factors.SortedLE) :
    path.factors = Stripping.ascendingFactors n := by
  exact sortedPrimeFactorization_eq_ascending
    path.factors_prod path.factors_prime hsorted

/-- The residual data of any nondecreasing peel path are canonical. -/
theorem peelPath_residuals_eq_ascending {n : ℕ} (path : PeelPath n)
    (hsorted : path.factors.SortedLE) :
    path.residuals = suffixProducts (Stripping.ascendingFactors n) := by
  calc
    path.residuals = suffixProducts path.factors := path.residuals_eq
    _ = suffixProducts (Stripping.ascendingFactors n) := by
      rw [peelPath_factors_eq_ascending path hsorted]

/-- The factor data of any nonincreasing peel path are canonical. -/
theorem peelPath_factors_eq_descending {n : ℕ} (path : PeelPath n)
    (hsorted : path.factors.SortedGE) :
    path.factors = Stripping.descendingFactors n := by
  exact sortedPrimeFactorization_eq_descending
    path.factors_prod path.factors_prime hsorted

/-- The residual data of any nonincreasing peel path are canonical. -/
theorem peelPath_residuals_eq_descending {n : ℕ} (path : PeelPath n)
    (hsorted : path.factors.SortedGE) :
    path.residuals = suffixProducts (Stripping.descendingFactors n) := by
  calc
    path.residuals = suffixProducts path.factors := path.residuals_eq
    _ = suffixProducts (Stripping.descendingFactors n) := by
      rw [peelPath_factors_eq_descending path hsorted]

/-- Two nondecreasing peel paths for the same integer have identical factor and
residual data. -/
theorem sortedLE_peelPath_data_unique {n : ℕ} (left right : PeelPath n)
    (hleft : left.factors.SortedLE)
    (hright : right.factors.SortedLE) :
    left.factors = right.factors ∧
      left.residuals = right.residuals := by
  constructor
  · calc
      left.factors = Stripping.ascendingFactors n :=
        peelPath_factors_eq_ascending left hleft
      _ = right.factors :=
        (peelPath_factors_eq_ascending right hright).symm
  · calc
      left.residuals = suffixProducts (Stripping.ascendingFactors n) :=
        peelPath_residuals_eq_ascending left hleft
      _ = right.residuals :=
        (peelPath_residuals_eq_ascending right hright).symm

/-- Two nonincreasing peel paths for the same integer have identical factor and
residual data. -/
theorem sortedGE_peelPath_data_unique {n : ℕ} (left right : PeelPath n)
    (hleft : left.factors.SortedGE)
    (hright : right.factors.SortedGE) :
    left.factors = right.factors ∧
      left.residuals = right.residuals := by
  constructor
  · calc
      left.factors = Stripping.descendingFactors n :=
        peelPath_factors_eq_descending left hleft
      _ = right.factors :=
        (peelPath_factors_eq_descending right hright).symm
  · calc
      left.residuals = suffixProducts (Stripping.descendingFactors n) :=
        peelPath_residuals_eq_descending left hleft
      _ = right.residuals :=
        (peelPath_residuals_eq_descending right hright).symm

/-- Data record for a concrete Monster certificate together with canonical
least/greatest well-founded paths and uniqueness of their factor/residual normal
forms. It intentionally lives in `Type`, because it contains path data. -/
structure CanonicalMonsterNormalFormData (n : ℕ) where
  certificate : ConcreteMonsterCertificate n
  least : WellFoundedPeelPath n
  greatest : WellFoundedPeelPath n
  least_factors :
    least.path.factors = Stripping.ascendingFactors n
  greatest_factors :
    greatest.path.factors = Stripping.descendingFactors n
  least_residuals :
    least.path.residuals = suffixProducts (Stripping.ascendingFactors n)
  greatest_residuals :
    greatest.path.residuals = suffixProducts (Stripping.descendingFactors n)
  ascending_data_unique :
    ∀ path : PeelPath n, path.factors.SortedLE →
      path.factors = least.path.factors ∧
        path.residuals = least.path.residuals
  descending_data_unique :
    ∀ path : PeelPath n, path.factors.SortedGE →
      path.factors = greatest.path.factors ∧
        path.residuals = greatest.path.residuals

/-- Proposition-valued canonical normal form. -/
def CanonicalMonsterNormalForm (n : ℕ) : Prop :=
  Nonempty (CanonicalMonsterNormalFormData n)

/-- Construct the canonical data record from any concrete certificate. -/
def canonicalMonsterNormalFormData_of_certificate {n : ℕ} (hn : 1 < n)
    (certificate : ConcreteMonsterCertificate n) :
    CanonicalMonsterNormalFormData n where
  certificate := certificate
  least := leastWellFoundedPeelPath hn
  greatest := greatestWellFoundedPeelPath hn
  least_factors := rfl
  greatest_factors := rfl
  least_residuals := rfl
  greatest_residuals := rfl
  ascending_data_unique := by
    intro path hsorted
    constructor
    · calc
        path.factors = Stripping.ascendingFactors n :=
          peelPath_factors_eq_ascending path hsorted
        _ = (leastWellFoundedPeelPath hn).path.factors := rfl
    · calc
        path.residuals = suffixProducts (Stripping.ascendingFactors n) :=
          peelPath_residuals_eq_ascending path hsorted
        _ = (leastWellFoundedPeelPath hn).path.residuals := rfl
  descending_data_unique := by
    intro path hsorted
    constructor
    · calc
        path.factors = Stripping.descendingFactors n :=
          peelPath_factors_eq_descending path hsorted
        _ = (greatestWellFoundedPeelPath hn).path.factors := rfl
    · calc
        path.residuals = suffixProducts (Stripping.descendingFactors n) :=
          peelPath_residuals_eq_descending path hsorted
        _ = (greatestWellFoundedPeelPath hn).path.residuals := rfl

/-- Canonical normal-form proposition from any concrete certificate. -/
theorem canonicalMonsterNormalForm_of_certificate {n : ℕ} (hn : 1 < n)
    (certificate : ConcreteMonsterCertificate n) :
    CanonicalMonsterNormalForm n := by
  show Nonempty (CanonicalMonsterNormalFormData n)
  exact ⟨canonicalMonsterNormalFormData_of_certificate hn certificate⟩

/-- Canonical pointwise Monster normal form. -/
theorem MONSTER_THEOREM_CANONICAL_NORMAL_FORM {n : ℕ} (hn : 1 < n) :
    CanonicalMonsterNormalForm n :=
  canonicalMonsterNormalForm_of_certificate hn
    (MONSTER_THEOREM_CERTIFICATE hn)

/-- At every nontrivial integer, the canonical normal-form proposition and the
named certificate are equivalent. -/
theorem CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE {n : ℕ}
    (hn : 1 < n) :
    CanonicalMonsterNormalForm n ↔ ConcreteMonsterCertificate n := by
  change Nonempty (CanonicalMonsterNormalFormData n) ↔
    ConcreteMonsterCertificate n
  constructor
  · intro h
    rcases h with ⟨data⟩
    exact data.certificate
  · intro h
    exact ⟨canonicalMonsterNormalFormData_of_certificate hn h⟩

/-- Zero-input universal canonical Monster theory. -/
def UniversalCanonicalMonsterTheory : Prop :=
  ∀ n : ℕ, 1 < n → CanonicalMonsterNormalForm n

/-- Universal canonical-normal-form root. -/
theorem MONSTER_THEOREM_CANONICAL_UNIVERSAL_ROOT :
    UniversalCanonicalMonsterTheory := by
  intro n hn
  exact MONSTER_THEOREM_CANONICAL_NORMAL_FORM hn

/-- The universal canonical root adds no assumption beyond the existing
universal named-certificate theorem. -/
theorem UNIVERSAL_CANONICAL_MONSTER_IFF_CERTIFICATE :
    UniversalCanonicalMonsterTheory ↔
      UniversalConcreteMonsterCertificateTheory := by
  constructor
  · intro h n hn
    exact (CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE hn).mp (h n hn)
  · intro h n hn
    exact (CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE hn).mpr (h n hn)

end Monster
end FactorExtrema
