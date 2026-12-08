import FactorExtremaMonsterAllPaths_uncompiled

/-!
# Exact peel-path / ordered-factorization isomorphism

A `PeelPath n` contains an ordered list of prime factors together with the
suffix-product residual chain and proof fields.  Conversely, any ordered prime
factorization of `n` determines exactly one such path.  This module prepares the
two constructions and proves that they are inverse, yielding an exact
pointwise equivalence.

The strict well-founded certificate carries no additional data: it is uniquely
determined by the underlying peel path.  Hence ordinary paths, well-founded
paths, and ordered prime factorizations form a triangle of exact equivalences.

This strengthens the permutation-orbit result from a one-way classification to
a trace-preserving two-sided isomorphism.  The filename is deliberately marked
`_uncompiled`; no native Lean or Lake execution is claimed.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- An arbitrary ordering of the complete prime factor multiset of `n`. -/
structure OrderedPrimeFactorization (n : ℕ) where
  factors : List ℕ
  factorsPrime : ∀ p ∈ factors, p.Prime
  factorsProd : factors.prod = n

namespace OrderedPrimeFactorization

/-- Every ordered prime factorization has length exactly `Ω n`. -/
theorem length_eq_omega {n : ℕ} (ordering : OrderedPrimeFactorization n) :
    ordering.factors.length = Ω n := by
  have hperm := primeFactorList_perm_ascending
    ordering.factorsProd ordering.factorsPrime
  calc
    ordering.factors.length =
        (Stripping.ascendingFactors n).length := hperm.length_eq
    _ = Ω n := Stripping.ascendingFactors_length n

/-- Build the unique peel path whose factor order is the supplied ordering. -/
def toPeelPath {n : ℕ} (ordering : OrderedPrimeFactorization n) :
    PeelPath n where
  factors := ordering.factors
  residuals := suffixProducts ordering.factors
  factors_prime := ordering.factorsPrime
  factors_prod := ordering.factorsProd
  factors_length := ordering.length_eq_omega
  residuals_eq := rfl
  residuals_length := by
    rw [suffixProducts_length, ordering.length_eq_omega]
  starts_at := by
    rw [suffixProducts_head?_eq_prod, ordering.factorsProd]
  ends_at := suffixProducts_getLast?_eq_one ordering.factors
  residual_dvd := by
    intro r hr
    have hd := mem_suffixProducts_dvd_prod hr
    rw [ordering.factorsProd] at hd
    exact hd
  valid := suffixProducts_isMultiplicativePeel ordering.factors

/-- Build the unique strict well-founded certificate for the supplied ordered
factorization. -/
def toWellFoundedPeelPath {n : ℕ}
    (ordering : OrderedPrimeFactorization n) :
    WellFoundedPeelPath n :=
  wellFoundedPeelPath ordering.toPeelPath

end OrderedPrimeFactorization

namespace PeelPath

/-- Forget only the residual/proof packaging and retain the ordered prime
factorization carried by a path. -/
def toOrderedPrimeFactorization {n : ℕ} (path : PeelPath n) :
    OrderedPrimeFactorization n where
  factors := path.factors
  factorsPrime := path.factors_prime
  factorsProd := path.factors_prod

end PeelPath

namespace WellFoundedPeelPath

/-- Retain the ordered prime factorization carried by the underlying path. -/
def toOrderedPrimeFactorization {n : ℕ}
    (path : WellFoundedPeelPath n) : OrderedPrimeFactorization n :=
  path.path.toOrderedPrimeFactorization

end WellFoundedPeelPath

/-- Ordered factorization is recovered exactly after path construction. -/
@[simp] theorem orderedPrimeFactorization_roundTrip {n : ℕ}
    (ordering : OrderedPrimeFactorization n) :
    ordering.toPeelPath.toOrderedPrimeFactorization = ordering := by
  cases ordering
  rfl

/-- A path is recovered exactly from its ordered factorization. -/
@[simp] theorem peelPath_roundTrip {n : ℕ} (path : PeelPath n) :
    path.toOrderedPrimeFactorization.toPeelPath = path := by
  apply peelPath_eq_of_data_eq
  · rfl
  · exact path.residuals_eq.symm

/-- Forgetting the strict certificate after constructing it returns the exact
underlying path. -/
@[simp] theorem peelPath_wellFounded_roundTrip {n : ℕ}
    (path : PeelPath n) :
    (wellFoundedPeelPath path).path = path :=
  rfl

/-- Reconstructing the strict certificate from its underlying path returns the
complete original certificate. -/
@[simp] theorem wellFoundedPeelPath_roundTrip {n : ℕ}
    (path : WellFoundedPeelPath n) :
    wellFoundedPeelPath path.path = path := by
  apply wellFoundedPeelPath_eq_of_path_eq
  rfl

/-- Ordered factorization is recovered exactly after strict path
construction. -/
@[simp] theorem orderedPrimeFactorization_wellFounded_roundTrip {n : ℕ}
    (ordering : OrderedPrimeFactorization n) :
    ordering.toWellFoundedPeelPath.toOrderedPrimeFactorization = ordering := by
  exact orderedPrimeFactorization_roundTrip ordering

/-- A strict path is recovered exactly from its ordered factorization. -/
@[simp] theorem wellFoundedPeelPath_factorization_roundTrip {n : ℕ}
    (path : WellFoundedPeelPath n) :
    path.toOrderedPrimeFactorization.toWellFoundedPeelPath = path := by
  apply wellFoundedPeelPath_eq_of_path_eq
  exact peelPath_roundTrip path.path

/-- Exact two-sided pointwise isomorphism between peel paths and ordered prime
factorizations. -/
def peelPathOrderedPrimeFactorizationEquiv (n : ℕ) :
    PeelPath n ≃ OrderedPrimeFactorization n where
  toFun := PeelPath.toOrderedPrimeFactorization
  invFun := OrderedPrimeFactorization.toPeelPath
  left_inv := peelPath_roundTrip
  right_inv := orderedPrimeFactorization_roundTrip

/-- Exact equivalence between a path and its unique strict well-founded
certificate. -/
def peelPathWellFoundedEquiv (n : ℕ) :
    PeelPath n ≃ WellFoundedPeelPath n where
  toFun := wellFoundedPeelPath
  invFun := fun path => path.path
  left_inv := peelPath_wellFounded_roundTrip
  right_inv := wellFoundedPeelPath_roundTrip

/-- Exact two-sided pointwise isomorphism between strict well-founded paths and
ordered prime factorizations. -/
def wellFoundedPeelPathOrderedPrimeFactorizationEquiv (n : ℕ) :
    WellFoundedPeelPath n ≃ OrderedPrimeFactorization n where
  toFun := WellFoundedPeelPath.toOrderedPrimeFactorization
  invFun := OrderedPrimeFactorization.toWellFoundedPeelPath
  left_inv := wellFoundedPeelPath_factorization_roundTrip
  right_inv := orderedPrimeFactorization_wellFounded_roundTrip

/-- Proposition-valued universal classification root. -/
def UniversalPeelPathFactorizationIsomorphism : Prop :=
  ∀ n : ℕ,
    Nonempty (PeelPath n ≃ OrderedPrimeFactorization n)

/-- Universal triangle of exact path/factorization equivalences. -/
def UniversalFullPeelPathIsomorphismTheory : Prop :=
  ∀ n : ℕ,
    Nonempty (PeelPath n ≃ OrderedPrimeFactorization n) ∧
    Nonempty (PeelPath n ≃ WellFoundedPeelPath n) ∧
    Nonempty (WellFoundedPeelPath n ≃ OrderedPrimeFactorization n)

/-- Every integer has the exact peel-path / factor-ordering equivalence. -/
theorem MONSTER_THEOREM_PEEL_PATH_FACTORIZATION_ISOMORPHISM_ROOT :
    UniversalPeelPathFactorizationIsomorphism := by
  intro n
  exact ⟨peelPathOrderedPrimeFactorizationEquiv n⟩

/-- Every integer has the full triangle of exact equivalences. -/
theorem MONSTER_THEOREM_FULL_PEEL_PATH_ISOMORPHISM_ROOT :
    UniversalFullPeelPathIsomorphismTheory := by
  intro n
  exact ⟨⟨peelPathOrderedPrimeFactorizationEquiv n⟩,
    ⟨peelPathWellFoundedEquiv n⟩,
    ⟨wellFoundedPeelPathOrderedPrimeFactorizationEquiv n⟩⟩

/-- Capstone extending the all-path terminal package with the exact two-sided
classification. -/
structure MonsterPathIsomorphismTerminalPackage : Prop where
  allPathsTerminal : MonsterAllPathsTerminalPackage
  pathFactorizationIsomorphism :
    UniversalPeelPathFactorizationIsomorphism
  fullPathIsomorphism : UniversalFullPeelPathIsomorphismTheory

/-- Strongest prepared zero-input root after adjoining the path isomorphism. -/
theorem MONSTER_THEOREM_PATH_ISOMORPHISM_TERMINAL_ROOT :
    MonsterPathIsomorphismTerminalPackage where
  allPathsTerminal := MONSTER_THEOREM_ALL_PATHS_TERMINAL_ROOT
  pathFactorizationIsomorphism :=
    MONSTER_THEOREM_PEEL_PATH_FACTORIZATION_ISOMORPHISM_ROOT
  fullPathIsomorphism := MONSTER_THEOREM_FULL_PEEL_PATH_ISOMORPHISM_ROOT

end Monster
end FactorExtrema
