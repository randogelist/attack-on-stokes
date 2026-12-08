import FactorExtremaMonsterAllPaths_uncompiled

/-!
# Exact peel-path / ordered-factorization isomorphism

A `PeelPath n` contains an ordered list of prime factors together with the
suffix-product residual chain and proof fields.  Conversely, any ordered prime
factorization of `n` determines exactly one such path.  This module prepares the
two constructions and proves that they are inverse, yielding an exact
pointwise equivalence.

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

/-- Exact two-sided pointwise isomorphism between peel paths and ordered prime
factorizations. -/
def peelPathOrderedPrimeFactorizationEquiv (n : ℕ) :
    PeelPath n ≃ OrderedPrimeFactorization n where
  toFun := PeelPath.toOrderedPrimeFactorization
  invFun := OrderedPrimeFactorization.toPeelPath
  left_inv := peelPath_roundTrip
  right_inv := orderedPrimeFactorization_roundTrip

/-- Proposition-valued universal classification root. -/
def UniversalPeelPathFactorizationIsomorphism : Prop :=
  ∀ n : ℕ,
    Nonempty (PeelPath n ≃ OrderedPrimeFactorization n)

/-- Every integer has the exact peel-path / factor-ordering equivalence. -/
theorem MONSTER_THEOREM_PEEL_PATH_FACTORIZATION_ISOMORPHISM_ROOT :
    UniversalPeelPathFactorizationIsomorphism := by
  intro n
  exact ⟨peelPathOrderedPrimeFactorizationEquiv n⟩

/-- Capstone extending the all-path terminal package with the exact two-sided
classification. -/
structure MonsterPathIsomorphismTerminalPackage : Prop where
  allPathsTerminal : MonsterAllPathsTerminalPackage
  pathFactorizationIsomorphism :
    UniversalPeelPathFactorizationIsomorphism

/-- Strongest prepared zero-input root after adjoining the path isomorphism. -/
theorem MONSTER_THEOREM_PATH_ISOMORPHISM_TERMINAL_ROOT :
    MonsterPathIsomorphismTerminalPackage where
  allPathsTerminal := MONSTER_THEOREM_ALL_PATHS_TERMINAL_ROOT
  pathFactorizationIsomorphism :=
    MONSTER_THEOREM_PEEL_PATH_FACTORIZATION_ISOMORPHISM_ROOT

end Monster
end FactorExtrema
