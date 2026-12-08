import FactorExtremaMonsterSharpExtremaV2_uncompiled

/-!
# Prime intersection of the exact factor-extrema count sectors

The corrected exact-extrema layer identifies the lower path-count extremum with
prime-power structure and the upper factorial extremum with squarefree
structure.  Their nontrivial intersection is exactly primality.

This module proves the intersection without assuming a separate
`IsPrimePow ∧ Squarefree ↔ Prime` bridge.  A prime has canonical ascending
factor list `[n]`, hence path-order count one and `Ω n = 1`.  Conversely, if
the path-order count is both one and `Nat.factorial (Ω n)`, then
`Nat.factorial (Ω n) = 1`; nontriviality excludes `Ω n = 0`, so the canonical
factor list has length one and its unique entry is the prime `n`.

Consequently, for every `1 < n`:

* `IsPrimePow n ∧ Squarefree n ↔ n.Prime`;
* the permutation count attains both extrema iff `n` is prime;
* the same simultaneous-extrema characterization holds for ordered prime
  factorizations, ordinary peel paths, and strict well-founded peel paths;
* uniqueness of the complete path object together with the factorial upper
  cardinality is equivalent to primality.

The filename is deliberately marked `_uncompiled`.  Prepared source is not a
native work pass, final certification, database admission, published binary,
or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- The canonical ascending prime-factor list of a prime is the singleton
containing the prime. -/
theorem prime_ascendingFactors_eq_singleton {n : ℕ}
    (hn : n.Prime) :
    Stripping.ascendingFactors n = [n] := by
  simpa [Stripping.ascendingFactors] using
    hn.primeFactorsList_pow 1

/-- A prime has arithmetic rank `Ω n = 1`. -/
theorem omega_eq_one_of_prime {n : ℕ} (hn : n.Prime) :
    Ω n = 1 := by
  calc
    Ω n = (Stripping.ascendingFactors n).length :=
      (Stripping.ascendingFactors_length n).symm
    _ = 1 := by rw [prime_ascendingFactors_eq_singleton hn]

/-- A prime has exactly one distinct prime-factor ordering. -/
theorem primeFactorPermutationCount_eq_one_of_prime
    {n : ℕ} (hn : n.Prime) :
    primeFactorPermutationCount n = 1 := by
  have hCanonical := prime_ascendingFactors_eq_singleton hn
  have hFinset :
      primeFactorPermutationFinset n = {[n]} := by
    ext factors
    rw [mem_primeFactorPermutationFinset, Finset.mem_singleton]
    constructor
    · intro hperm
      have hreplicate :
          List.Perm factors (List.replicate 1 n) := by
        simpa [hCanonical] using hperm
      simpa using eq_replicate_of_perm_replicate hreplicate
    · intro hEq
      subst factors
      simpa [hCanonical]
  rw [primeFactorPermutationCount, hFinset]
  simp

/-- A prime simultaneously attains the lower singleton count and the factorial
upper count. -/
theorem prime_attains_both_path_count_extrema
    {n : ℕ} (hn : n.Prime) :
    primeFactorPermutationCount n = 1 ∧
      primeFactorPermutationCount n = Nat.factorial (Ω n) := by
  have hOne := primeFactorPermutationCount_eq_one_of_prime hn
  refine ⟨hOne, ?_⟩
  calc
    primeFactorPermutationCount n = 1 := hOne
    _ = Nat.factorial (Ω n) := by rw [omega_eq_one_of_prime hn]

/-- Nontriviality forces positive arithmetic rank. -/
theorem omega_pos_of_one_lt {n : ℕ} (hn : 1 < n) :
    0 < Ω n := by
  rw [← Stripping.ascendingFactors_length n]
  exact List.length_pos.mpr
    ⟨n.minFac, Stripping.minFac_mem_ascending hn⟩

/-- If the count is simultaneously one and factorial, the arithmetic rank is
one. -/
theorem omega_eq_one_of_count_extrema {n : ℕ} (hn : 1 < n)
    (hOne : primeFactorPermutationCount n = 1)
    (hFactorial : primeFactorPermutationCount n = Nat.factorial (Ω n)) :
    Ω n = 1 := by
  have hFactOne : Nat.factorial (Ω n) = 1 := hFactorial.symm.trans hOne
  rcases Nat.factorial_eq_one.mp hFactOne with hZero | hOneRank
  · exact (Nat.ne_of_gt (omega_pos_of_one_lt hn) hZero).elim
  · exact hOneRank

/-- Arithmetic rank one forces primality for a nontrivial natural, read through
the canonical prime-factor list. -/
theorem prime_of_omega_eq_one {n : ℕ} (hn : 1 < n)
    (hOmega : Ω n = 1) : n.Prime := by
  have hLength : (Stripping.ascendingFactors n).length = 1 := by
    calc
      (Stripping.ascendingFactors n).length = Ω n :=
        Stripping.ascendingFactors_length n
      _ = 1 := hOmega
  rcases List.length_eq_one.mp hLength with ⟨p, hFactors⟩
  have hpMem : p ∈ Stripping.ascendingFactors n := by
    simp [hFactors]
  have hpPrime : p.Prime :=
    Stripping.prime_of_mem_ascending hpMem
  have hProd := Stripping.ascendingFactors_prod (by omega : n ≠ 0)
  rw [hFactors] at hProd
  simp at hProd
  exact hProd ▸ hpPrime

/-- Simultaneous attainment of both count extrema forces primality. -/
theorem prime_of_path_count_extrema {n : ℕ} (hn : 1 < n)
    (hOne : primeFactorPermutationCount n = 1)
    (hFactorial : primeFactorPermutationCount n = Nat.factorial (Ω n)) :
    n.Prime :=
  prime_of_omega_eq_one hn
    (omega_eq_one_of_count_extrema hn hOne hFactorial)

/-- Exact count-theoretic characterization of primality. -/
theorem primeFactorPermutationCount_both_extrema_iff_prime
    {n : ℕ} (hn : 1 < n) :
    (primeFactorPermutationCount n = 1 ∧
      primeFactorPermutationCount n = Nat.factorial (Ω n)) ↔ n.Prime := by
  constructor
  · rintro ⟨hOne, hFactorial⟩
    exact prime_of_path_count_extrema hn hOne hFactorial
  · intro hPrime
    exact prime_attains_both_path_count_extrema hPrime

/-- The intersection of prime-power and squarefree structure is exactly
primality on the nontrivial naturals. -/
theorem primePower_and_squarefree_iff_prime {n : ℕ}
    (hn : 1 < n) :
    (IsPrimePow n ∧ Squarefree n) ↔ n.Prime := by
  constructor
  · rintro ⟨hPrimePower, hSquarefree⟩
    apply prime_of_path_count_extrema hn
    · exact primePower_primeFactorPermutationCount_eq_one hPrimePower
    · exact
        (primeFactorPermutationCount_eq_factorial_iff_squarefree
          (by omega : n ≠ 0)).2 hSquarefree
  · intro hPrime
    rcases prime_attains_both_path_count_extrema hPrime with
      ⟨hOne, hFactorial⟩
    exact ⟨
      (primeFactorPermutationCount_eq_one_iff_primePower_v2 hn).1 hOne,
      (primeFactorPermutationCount_eq_factorial_iff_squarefree
        (by omega : n ≠ 0)).1 hFactorial⟩

/-- Simultaneous lower and upper ordered-factorization cardinality characterizes
primality. -/
theorem orderedPrimeFactorization_card_both_extrema_iff_prime
    (n : ℕ) [NeZero n] (hn : 1 < n) :
    (Fintype.card (OrderedPrimeFactorization n) = 1 ∧
      Fintype.card (OrderedPrimeFactorization n) = Nat.factorial (Ω n)) ↔
      n.Prime := by
  rw [orderedPrimeFactorization_card_eq_count,
    orderedPrimeFactorization_card_eq_count]
  exact primeFactorPermutationCount_both_extrema_iff_prime hn

/-- Simultaneous lower and upper ordinary-path cardinality characterizes
primality. -/
theorem peelPath_card_both_extrema_iff_prime
    (n : ℕ) [NeZero n] (hn : 1 < n) :
    (Fintype.card (PeelPath n) = 1 ∧
      Fintype.card (PeelPath n) = Nat.factorial (Ω n)) ↔ n.Prime := by
  rw [peelPath_card_eq_count, peelPath_card_eq_count]
  exact primeFactorPermutationCount_both_extrema_iff_prime hn

/-- Simultaneous lower and upper strict-path cardinality characterizes
primality. -/
theorem wellFoundedPeelPath_card_both_extrema_iff_prime
    (n : ℕ) [NeZero n] (hn : 1 < n) :
    (Fintype.card (WellFoundedPeelPath n) = 1 ∧
      Fintype.card (WellFoundedPeelPath n) = Nat.factorial (Ω n)) ↔
      n.Prime := by
  rw [wellFoundedPeelPath_card_eq_count,
    wellFoundedPeelPath_card_eq_count]
  exact primeFactorPermutationCount_both_extrema_iff_prime hn

/-- Complete ordinary-path uniqueness together with factorial cardinality is
exactly primality. -/
theorem peelPath_unique_and_factorial_card_iff_prime
    (n : ℕ) [NeZero n] (hn : 1 < n) :
    ((∀ left right : PeelPath n, left = right) ∧
      Fintype.card (PeelPath n) = Nat.factorial (Ω n)) ↔ n.Prime := by
  constructor
  · rintro ⟨hUnique, hFactorialCard⟩
    have hPrimePower : IsPrimePow n :=
      (all_peelPaths_equal_iff_primePower_v2 hn).1 hUnique
    apply prime_of_path_count_extrema hn
    · exact primePower_primeFactorPermutationCount_eq_one hPrimePower
    · simpa [peelPath_card_eq_count] using hFactorialCard
  · intro hPrime
    rcases prime_attains_both_path_count_extrema hPrime with
      ⟨hOne, hFactorial⟩
    have hPrimePower : IsPrimePow n :=
      (primeFactorPermutationCount_eq_one_iff_primePower_v2 hn).1 hOne
    exact ⟨
      (all_peelPaths_equal_iff_primePower_v2 hn).2 hPrimePower,
      by simpa [peelPath_card_eq_count] using hFactorial⟩

/-- Complete strict-certificate uniqueness together with factorial cardinality
is exactly primality. -/
theorem wellFoundedPeelPath_unique_and_factorial_card_iff_prime
    (n : ℕ) [NeZero n] (hn : 1 < n) :
    ((∀ left right : WellFoundedPeelPath n, left = right) ∧
      Fintype.card (WellFoundedPeelPath n) = Nat.factorial (Ω n)) ↔
      n.Prime := by
  constructor
  · rintro ⟨hUnique, hFactorialCard⟩
    have hPrimePower : IsPrimePow n :=
      (all_wellFoundedPeelPaths_equal_iff_primePower_v2 hn).1 hUnique
    apply prime_of_path_count_extrema hn
    · exact primePower_primeFactorPermutationCount_eq_one hPrimePower
    · simpa [wellFoundedPeelPath_card_eq_count] using hFactorialCard
  · intro hPrime
    rcases prime_attains_both_path_count_extrema hPrime with
      ⟨hOne, hFactorial⟩
    have hPrimePower : IsPrimePow n :=
      (primeFactorPermutationCount_eq_one_iff_primePower_v2 hn).1 hOne
    exact ⟨
      (all_wellFoundedPeelPaths_equal_iff_primePower_v2 hn).2
        hPrimePower,
      by simpa [wellFoundedPeelPath_card_eq_count] using hFactorial⟩

/-- Universal prime-intersection theory. -/
def UniversalPrimeExtremaIntersectionTheory : Prop :=
  (∀ n : ℕ, 1 < n →
    ((primeFactorPermutationCount n = 1 ∧
      primeFactorPermutationCount n = Nat.factorial (Ω n)) ↔ n.Prime)) ∧
  (∀ n : ℕ, 1 < n →
    ((IsPrimePow n ∧ Squarefree n) ↔ n.Prime))

/-- Zero-input prime-intersection root. -/
theorem MONSTER_THEOREM_PRIME_EXTREMA_INTERSECTION_ROOT :
    UniversalPrimeExtremaIntersectionTheory := by
  exact ⟨
    fun _ hn =>
      primeFactorPermutationCount_both_extrema_iff_prime hn,
    fun _ hn => primePower_and_squarefree_iff_prime hn⟩

/-- Capstone adjoining the prime intersection to the corrected exact-extrema
package. -/
structure MonsterPrimeIntersectionTerminalPackage : Prop where
  sharpExtremaTerminal : MonsterSharpExtremaTerminalPackageV2
  primeIntersection : UniversalPrimeExtremaIntersectionTheory

/-- Strongest prepared unconditional prime-intersection root. -/
theorem MONSTER_THEOREM_PRIME_INTERSECTION_TERMINAL_ROOT :
    MonsterPrimeIntersectionTerminalPackage where
  sharpExtremaTerminal :=
    MONSTER_THEOREM_SHARP_EXTREMA_TERMINAL_ROOT_V2
  primeIntersection :=
    MONSTER_THEOREM_PRIME_EXTREMA_INTERSECTION_ROOT

end Monster
end FactorExtrema
