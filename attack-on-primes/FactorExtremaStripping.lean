import FactorExtremaRank
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Canonical prime stripping

The least-prime coatom map removes one occurrence of the smallest prime
factor.  The greatest-prime coatom map removes one occurrence of the largest
prime factor.  The standard prime-factor list records the first process in
nondecreasing order; reversing it records the same multiset in nonincreasing
order.

This file separates the one-step divisor-lattice operation from the complete
ordered factor lists.  Every nontrivial step lowers `Ω` by exactly one and
subtracts one basis vector from the factorization coordinate.

Prepared source is universal and example-free. It is not a native work pass or
final certification claim.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Stripping

/-- Prime factors counted with multiplicity, in nondecreasing order. -/
def ascendingFactors (n : ℕ) : List ℕ :=
  n.primeFactorsList

/-- The same prime-factor multiset, in nonincreasing order. -/
def descendingFactors (n : ℕ) : List ℕ :=
  n.primeFactorsList.reverse

/-- The ascending list is nonempty exactly for a nontrivial integer. -/
theorem ascendingFactors_ne_nil_iff (n : ℕ) :
    ascendingFactors n ≠ [] ↔ 1 < n := by
  exact Nat.primeFactorsList_ne_nil n

/-- The first least-prime stripping step is the defining recursion of the
ordered prime-factor list. -/
theorem ascendingFactors_cons {n : ℕ} (hn : 1 < n) :
    ascendingFactors n =
      n.minFac :: ascendingFactors (maxProperFactor n) := by
  have htwo : 2 ≤ n := hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 :=
    Nat.exists_eq_add_of_le' htwo
  simpa [ascendingFactors, maxProperFactor] using
    Nat.primeFactorsList_add_two k

/-- Every entry of the ascending list is prime. -/
theorem prime_of_mem_ascending {n p : ℕ}
    (hp : p ∈ ascendingFactors n) : p.Prime := by
  change p ∈ n.primeFactorsList at hp
  exact Nat.prime_of_mem_primeFactorsList hp

/-- Every entry of the descending list is prime. -/
theorem prime_of_mem_descending {n p : ℕ}
    (hp : p ∈ descendingFactors n) : p.Prime := by
  apply prime_of_mem_ascending
  simpa [descendingFactors, ascendingFactors] using hp

/-- The ascending list multiplies back to the original integer. -/
theorem ascendingFactors_prod {n : ℕ} (hn : n ≠ 0) :
    (ascendingFactors n).prod = n := by
  simpa [ascendingFactors] using Nat.prod_primeFactorsList hn

/-- The descending list multiplies back to the same integer. -/
theorem descendingFactors_prod {n : ℕ} (hn : n ≠ 0) :
    (descendingFactors n).prod = n := by
  simpa [descendingFactors] using Nat.prod_primeFactorsList hn

/-- The ascending factor list is weakly increasing. -/
theorem ascendingFactors_sorted (n : ℕ) :
    (ascendingFactors n).SortedLE := by
  exact Nat.primeFactorsList_sorted n

/-- The descending factor list is weakly decreasing. -/
theorem descendingFactors_sorted (n : ℕ) :
    (descendingFactors n).SortedGE := by
  simpa [descendingFactors, ascendingFactors] using
    (Nat.primeFactorsList_sorted n).reverse

/-- The two ordered lists differ only by permutation. -/
theorem descendingFactors_perm_ascending (n : ℕ) :
    List.Perm (descendingFactors n) (ascendingFactors n) := by
  exact List.reverse_perm _

/-- Both stripping directions have exactly `Ω(n)` entries. -/
theorem ascendingFactors_length (n : ℕ) :
    (ascendingFactors n).length = Ω n := by
  rfl

/-- Both stripping directions have exactly `Ω(n)` entries. -/
theorem descendingFactors_length (n : ℕ) :
    (descendingFactors n).length = Ω n := by
  simp [descendingFactors, ascendingFactors,
    ArithmeticFunction.cardFactors_apply]

/-- The least prime factor occurs in the ascending extraction list. -/
theorem minFac_mem_ascending {n : ℕ} (hn : 1 < n) :
    n.minFac ∈ ascendingFactors n := by
  rw [ascendingFactors_cons hn]
  simp

/-- The greatest prime factor occurs in the ascending list. -/
theorem maxPrimeFactor_mem_ascending {n : ℕ} (hn : 1 < n) :
    maxPrimeFactor n ∈ ascendingFactors n := by
  change maxPrimeFactor n ∈ n.primeFactorsList
  exact (Nat.mem_primeFactors_iff_mem_primeFactorsList).mp
    (maxPrimeFactor_mem hn)

/-- The greatest prime factor occurs in the descending extraction list. -/
theorem maxPrimeFactor_mem_descending {n : ℕ} (hn : 1 < n) :
    maxPrimeFactor n ∈ descendingFactors n := by
  simpa [descendingFactors, ascendingFactors] using
    maxPrimeFactor_mem_ascending hn

/-- Every extracted prime lies above the least prime endpoint. -/
theorem minFac_le_of_mem_ascending {n p : ℕ} (hn : 1 < n)
    (hp : p ∈ ascendingFactors n) : n.minFac ≤ p := by
  change p ∈ n.primeFactorsList at hp
  exact Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactorsList hp).two_le
    (Nat.dvd_of_mem_primeFactorsList hp)

/-- Every extracted prime lies below the greatest prime endpoint. -/
theorem le_maxPrimeFactor_of_mem_ascending {n p : ℕ} (hn : 1 < n)
    (hp : p ∈ ascendingFactors n) : p ≤ maxPrimeFactor n := by
  change p ∈ n.primeFactorsList at hp
  apply primeFactor_le_maxPrimeFactor hn
  exact (Nat.mem_primeFactors_iff_mem_primeFactorsList).mpr hp

/-- Removing the least prime subtracts one unit at its exponent coordinate. -/
theorem leastPrime_strip_factorization {n : ℕ} (hn : 1 < n) :
    (maxProperFactor n).factorization =
      n.factorization - Finsupp.single n.minFac 1 := by
  unfold maxProperFactor
  rw [Nat.factorization_div (Nat.minFac_dvd n),
    (Nat.minFac_prime (by omega : n ≠ 1)).factorization]

/-- Removing the greatest prime subtracts one unit at its exponent
coordinate. -/
theorem greatestPrime_strip_factorization {n : ℕ} (hn : 1 < n) :
    (leastPrimeCoatom n).factorization =
      n.factorization - Finsupp.single (maxPrimeFactor n) 1 := by
  unfold leastPrimeCoatom
  rw [Nat.factorization_div (maxPrimeFactor_dvd hn),
    (maxPrimeFactor_prime hn).factorization]

/-- One canonical saturated downward step in the divisor lattice. -/
structure CanonicalStripStep (n : ℕ) where
  selectedPrime : ℕ
  remainder : ℕ
  selectedPrime_prime : selectedPrime.Prime
  selectedPrime_mul_remainder : selectedPrime * remainder = n
  remainder_lt : remainder < n
  factorization_remainder :
    remainder.factorization =
      n.factorization - Finsupp.single selectedPrime 1
  rank_remainder : Ω remainder = Ω n - 1

/-- The greatest-coatom step: remove the least prime factor. -/
def leastPrimeStripStep {n : ℕ} (hn : 1 < n) :
    CanonicalStripStep n where
  selectedPrime := n.minFac
  remainder := maxProperFactor n
  selectedPrime_prime := Nat.minFac_prime (by omega)
  selectedPrime_mul_remainder := minFac_mul_maxProperFactor n
  remainder_lt := maxProperFactor_lt hn
  factorization_remainder := leastPrime_strip_factorization hn
  rank_remainder := Rank.omega_maxProperFactor hn

/-- The least-coatom step: remove the greatest prime factor. -/
def greatestPrimeStripStep {n : ℕ} (hn : 1 < n) :
    CanonicalStripStep n where
  selectedPrime := maxPrimeFactor n
  remainder := leastPrimeCoatom n
  selectedPrime_prime := maxPrimeFactor_prime hn
  selectedPrime_mul_remainder := maxPrimeFactor_mul_leastPrimeCoatom hn
  remainder_lt := leastPrimeCoatom_lt hn
  factorization_remainder := greatestPrime_strip_factorization hn
  rank_remainder := Rank.omega_leastPrimeCoatom hn

/-- Complete ordered-factor package for one nontrivial integer. -/
def CanonicalStrippingPackage (n : ℕ) : Prop :=
  (ascendingFactors n).prod = n ∧
  (descendingFactors n).prod = n ∧
  (ascendingFactors n).SortedLE ∧
  (descendingFactors n).SortedGE ∧
  List.Perm (descendingFactors n) (ascendingFactors n) ∧
  n.minFac ∈ ascendingFactors n ∧
  maxPrimeFactor n ∈ descendingFactors n ∧
  (ascendingFactors n).length = Ω n ∧
  (descendingFactors n).length = Ω n ∧
  Ω (maxProperFactor n) = Ω n - 1 ∧
  Ω (leastPrimeCoatom n) = Ω n - 1

/-- The two deterministic boundary paths recover the complete prime-factor
multiset in opposite orders. -/
theorem CANONICAL_STRIPPING_PACKAGE {n : ℕ} (hn : 1 < n) :
    CanonicalStrippingPackage n := by
  exact ⟨ascendingFactors_prod (by omega),
    descendingFactors_prod (by omega),
    ascendingFactors_sorted n,
    descendingFactors_sorted n,
    descendingFactors_perm_ascending n,
    minFac_mem_ascending hn,
    maxPrimeFactor_mem_descending hn,
    ascendingFactors_length n,
    descendingFactors_length n,
    Rank.omega_maxProperFactor hn,
    Rank.omega_leastPrimeCoatom hn⟩

end Stripping
end FactorExtrema
