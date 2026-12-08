import FactorExtremaMonsterPrimeIntersection_uncompiled

/-!
# Exact rank-two factor-extrema path-orbit classification

At arithmetic rank `Ω n = 2`, the universal finite-orbit bounds collapse to

`1 ≤ primeFactorPermutationCount n ≤ 2`.

Therefore the count is exactly one or two.  The corrected lower-extremum theorem
identifies count one with prime-power structure, while the sharp upper-extremum
theorem identifies count two with squarefree structure.  These alternatives
are disjoint because their intersection would be prime, whereas a prime has
rank one.

Thus every nontrivial rank-two integer has one of two exact path geometries:

* a prime-power square, with one complete path object;
* a squarefree product of two distinct primes, with two path objects and
  distinct least-first and greatest-first canonical endpoints.

The classification is transported to ordered prime factorizations, ordinary
peel paths, and strict well-founded peel paths.

The filename is deliberately marked `_uncompiled`.  Prepared source is not a
native work pass, final certification, database admission, published binary,
or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- At arithmetic rank two the distinct-order count is one or two. -/
theorem rankTwo_permutationCount_eq_one_or_two {n : ℕ}
    (hOmega : Ω n = 2) :
    primeFactorPermutationCount n = 1 ∨
      primeFactorPermutationCount n = 2 := by
  have hBounds := primeFactorPermutationCount_bounds n
  have hUpper : primeFactorPermutationCount n ≤ 2 := by
    simpa [hOmega] using hBounds.2
  omega

/-- At rank two, count one is exactly prime-power structure. -/
theorem rankTwo_permutationCount_eq_one_iff_primePower
    {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2) :
    primeFactorPermutationCount n = 1 ↔ IsPrimePow n :=
  primeFactorPermutationCount_eq_one_iff_primePower_v2 hn

/-- At rank two, count two is exactly squarefree structure. -/
theorem rankTwo_permutationCount_eq_two_iff_squarefree
    {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2) :
    primeFactorPermutationCount n = 2 ↔ Squarefree n := by
  simpa [hOmega] using
    (primeFactorPermutationCount_eq_factorial_iff_squarefree
      (by omega : n ≠ 0))

/-- A rank-two nontrivial natural is not prime. -/
theorem rankTwo_not_prime {n : ℕ} (hn : 1 < n)
    (hOmega : Ω n = 2) : ¬n.Prime := by
  intro hPrime
  have hRankOne := omega_eq_one_of_prime hPrime
  omega

/-- Prime-power and squarefree rank-two structures are disjoint. -/
theorem rankTwo_not_primePower_and_squarefree
    {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2) :
    ¬(IsPrimePow n ∧ Squarefree n) := by
  intro hBoth
  exact rankTwo_not_prime hn hOmega
    ((primePower_and_squarefree_iff_prime hn).1 hBoth)

/-- Exact structural dichotomy at arithmetic rank two. -/
theorem rankTwo_primePower_or_squarefree
    {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2) :
    IsPrimePow n ∨ Squarefree n := by
  rcases rankTwo_permutationCount_eq_one_or_two hOmega with
    hOne | hTwo
  · exact Or.inl
      ((rankTwo_permutationCount_eq_one_iff_primePower
        hn hOmega).1 hOne)
  · exact Or.inr
      ((rankTwo_permutationCount_eq_two_iff_squarefree
        hn hOmega).1 hTwo)

/-- The structural alternatives form an exclusive dichotomy. -/
theorem rankTwo_primePower_xor_squarefree
    {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2) :
    (IsPrimePow n ∧ ¬Squarefree n) ∨
      (Squarefree n ∧ ¬IsPrimePow n) := by
  rcases rankTwo_primePower_or_squarefree hn hOmega with
    hPrimePower | hSquarefree
  · exact Or.inl ⟨hPrimePower, fun hSquarefree =>
      rankTwo_not_primePower_and_squarefree hn hOmega
        ⟨hPrimePower, hSquarefree⟩⟩
  · exact Or.inr ⟨hSquarefree, fun hPrimePower =>
      rankTwo_not_primePower_and_squarefree hn hOmega
        ⟨hPrimePower, hSquarefree⟩⟩

/-- Equality of the two canonical endpoint paths forces prime-power structure. -/
theorem primePower_of_leastPeelPath_eq_greatest
    {n : ℕ} (hn : 1 < n)
    (hEq : leastPeelPath hn = greatestPeelPath hn) :
    IsPrimePow n := by
  have hCanonical :=
    congrArg (fun path : PeelPath n => path.factors) hEq
  change Stripping.ascendingFactors n =
    Stripping.descendingFactors n at hCanonical
  have hDescendingOnAscending :
      (Stripping.ascendingFactors n).SortedGE := by
    rw [hCanonical]
    exact Stripping.descendingFactors_sorted n
  have hPairwise :
      (Stripping.ascendingFactors n).Pairwise (· = ·) :=
    pairwise_eq_of_sortedLE_sortedGE_v2
      (Stripping.ascendingFactors_sorted n)
      hDescendingOnAscending
  have hEndpoints : n.minFac = maxPrimeFactor n :=
    eq_of_mem_of_mem_of_pairwise_eq_v2 hPairwise
      (Stripping.minFac_mem_ascending hn)
      (Stripping.maxPrimeFactor_mem_ascending hn)
  exact (PrimeSupport.MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER hn).1
    hEndpoints

/-- In the squarefree rank-two sector, the least-first and greatest-first paths
are distinct complete objects. -/
theorem rankTwo_squarefree_leastPeelPath_ne_greatest
    {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2)
    (hSquarefree : Squarefree n) :
    leastPeelPath hn ≠ greatestPeelPath hn := by
  intro hEq
  exact rankTwo_not_primePower_and_squarefree hn hOmega
    ⟨primePower_of_leastPeelPath_eq_greatest hn hEq,
      hSquarefree⟩

/-- The strict well-founded canonical endpoints are also distinct in the
squarefree rank-two sector. -/
theorem rankTwo_squarefree_leastWellFounded_ne_greatest
    {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 2)
    (hSquarefree : Squarefree n) :
    leastWellFoundedPeelPath hn ≠ greatestWellFoundedPeelPath hn := by
  intro hEq
  apply rankTwo_squarefree_leastPeelPath_ne_greatest
    hn hOmega hSquarefree
  exact congrArg (fun path : WellFoundedPeelPath n => path.path) hEq

/-- Ordered-factorization cardinality is one or two at rank two. -/
theorem rankTwo_orderedPrimeFactorization_card_eq_one_or_two
    (n : ℕ) [NeZero n] (hOmega : Ω n = 2) :
    Fintype.card (OrderedPrimeFactorization n) = 1 ∨
      Fintype.card (OrderedPrimeFactorization n) = 2 := by
  simpa [orderedPrimeFactorization_card_eq_count] using
    (rankTwo_permutationCount_eq_one_or_two hOmega)

/-- Ordinary-path cardinality is one or two at rank two. -/
theorem rankTwo_peelPath_card_eq_one_or_two
    (n : ℕ) [NeZero n] (hOmega : Ω n = 2) :
    Fintype.card (PeelPath n) = 1 ∨
      Fintype.card (PeelPath n) = 2 := by
  simpa [peelPath_card_eq_count] using
    (rankTwo_permutationCount_eq_one_or_two hOmega)

/-- Strict well-founded path cardinality is one or two at rank two. -/
theorem rankTwo_wellFoundedPeelPath_card_eq_one_or_two
    (n : ℕ) [NeZero n] (hOmega : Ω n = 2) :
    Fintype.card (WellFoundedPeelPath n) = 1 ∨
      Fintype.card (WellFoundedPeelPath n) = 2 := by
  simpa [wellFoundedPeelPath_card_eq_count] using
    (rankTwo_permutationCount_eq_one_or_two hOmega)

/-- Exact ordinary-path cardinality in the squarefree rank-two sector. -/
theorem rankTwo_squarefree_peelPath_card_eq_two
    (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    Fintype.card (PeelPath n) = 2 := by
  rw [peelPath_card_eq_count]
  exact (rankTwo_permutationCount_eq_two_iff_squarefree
    hn hOmega).2 hSquarefree

/-- Exact strict-path cardinality in the squarefree rank-two sector. -/
theorem rankTwo_squarefree_wellFoundedPeelPath_card_eq_two
    (n : ℕ) [NeZero n] (hn : 1 < n)
    (hOmega : Ω n = 2) (hSquarefree : Squarefree n) :
    Fintype.card (WellFoundedPeelPath n) = 2 := by
  rw [wellFoundedPeelPath_card_eq_count]
  exact (rankTwo_permutationCount_eq_two_iff_squarefree
    hn hOmega).2 hSquarefree

/-- Exact ordinary-path cardinality in the prime-power rank-two sector. -/
theorem rankTwo_primePower_peelPath_card_eq_one
    (n : ℕ) [NeZero n] (hPrimePower : IsPrimePow n) :
    Fintype.card (PeelPath n) = 1 :=
  primePower_peelPath_card_eq_one n hPrimePower

/-- Universal rank-two path-orbit classification. -/
def UniversalRankTwoPathOrbitTheory : Prop :=
  ∀ n : ℕ, 1 < n → Ω n = 2 →
    (primeFactorPermutationCount n = 1 ∨
      primeFactorPermutationCount n = 2) ∧
    (primeFactorPermutationCount n = 1 ↔ IsPrimePow n) ∧
    (primeFactorPermutationCount n = 2 ↔ Squarefree n) ∧
    ¬n.Prime ∧
    ((IsPrimePow n ∧ ¬Squarefree n) ∨
      (Squarefree n ∧ ¬IsPrimePow n))

/-- Zero-input rank-two classification root. -/
theorem MONSTER_THEOREM_RANK_TWO_PATH_ORBIT_ROOT :
    UniversalRankTwoPathOrbitTheory := by
  intro n hn hOmega
  exact ⟨rankTwo_permutationCount_eq_one_or_two hOmega,
    rankTwo_permutationCount_eq_one_iff_primePower hn hOmega,
    rankTwo_permutationCount_eq_two_iff_squarefree hn hOmega,
    rankTwo_not_prime hn hOmega,
    rankTwo_primePower_xor_squarefree hn hOmega⟩

/-- Capstone adjoining the exact rank-two orbit geometry to the prime
intersection package. -/
structure MonsterRankTwoOrbitTerminalPackage : Prop where
  primeIntersectionTerminal : MonsterPrimeIntersectionTerminalPackage
  rankTwoOrbit : UniversalRankTwoPathOrbitTheory

/-- Strongest prepared unconditional rank-two orbit root. -/
theorem MONSTER_THEOREM_RANK_TWO_ORBIT_TERMINAL_ROOT :
    MonsterRankTwoOrbitTerminalPackage where
  primeIntersectionTerminal :=
    MONSTER_THEOREM_PRIME_INTERSECTION_TERMINAL_ROOT
  rankTwoOrbit := MONSTER_THEOREM_RANK_TWO_PATH_ORBIT_ROOT

end Monster
end FactorExtrema
