import FactorExtremaMonsterSharpBounds_uncompiled

/-!
# Exact lower and upper extrema of the factor-extrema path count

The sharp-bounds layer already proves that the factorial upper bound is attained
exactly for squarefree nonzero naturals and that prime powers attain the lower
bound one.  This module proves the missing converse for the lower bound.

If the finite permutation orbit has cardinality one, then its ascending and
descending canonical representatives coincide.  That common list is sorted in
both directions, hence every pair of its members is equal.  In particular
`n.minFac = maxPrimeFactor n`; the existing prime-support theorem identifies
this equality exactly with `IsPrimePow n`.

Consequently, for every nontrivial natural:

* path count `= 1` if and only if the number is a prime power;
* path count `= Nat.factorial (Ω n)` if and only if the number is squarefree;
* complete ordinary-path uniqueness is equivalent to prime-power structure;
* complete well-founded-certificate uniqueness is equivalent to prime-power
  structure.

The filename is deliberately marked `_uncompiled`.  Prepared source is not a
native work pass, final certification, database admission, published binary,
or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- A finite permutation orbit of cardinality one has identical ascending and
descending canonical representatives. -/
theorem canonicalFactorLists_eq_of_permutationCount_eq_one {n : ℕ}
    (hcount : primeFactorPermutationCount n = 1) :
    Stripping.ascendingFactors n = Stripping.descendingFactors n := by
  change (primeFactorPermutationFinset n).card = 1 at hcount
  rcases Finset.card_eq_one.mp hcount with ⟨factors, hsingleton⟩
  have hAscending :
      Stripping.ascendingFactors n ∈
        primeFactorPermutationFinset n :=
    (mem_primeFactorPermutationFinset).2 (List.Perm.refl _)
  have hDescending :
      Stripping.descendingFactors n ∈
        primeFactorPermutationFinset n :=
    (mem_primeFactorPermutationFinset).2
      (Stripping.descendingFactors_perm_ascending n)
  have hAscendingEq : Stripping.ascendingFactors n = factors := by
    simpa [hsingleton] using hAscending
  have hDescendingEq : Stripping.descendingFactors n = factors := by
    simpa [hsingleton] using hDescending
  exact hAscendingEq.trans hDescendingEq.symm

/-- A natural-number list sorted in both directions is pairwise equality. -/
theorem pairwise_eq_of_sortedLE_sortedGE {factors : List ℕ}
    (hle : factors.SortedLE) (hge : factors.SortedGE) :
    factors.Pairwise (· = ·) := by
  have hBoth :
      factors.Pairwise (fun a b : ℕ => a ≤ b ∧ a ≥ b) :=
    pairwise_and_iff.2 ⟨hle.pairwise, hge.pairwise⟩
  exact List.Pairwise.imp
    (fun h => Nat.le_antisymm h.1 h.2) hBoth

/-- Any two members of a pairwise-equality list are equal. -/
theorem eq_of_mem_of_mem_of_pairwise_eq {α : Type*}
    {factors : List α} (hPairwise : factors.Pairwise (· = ·))
    {a b : α} (ha : a ∈ factors) (hb : b ∈ factors) : a = b := by
  induction factors with
  | nil => simp at ha
  | cons head tail ih =>
      rcases List.pairwise_cons.mp hPairwise with ⟨hHead, hTail⟩
      rcases List.mem_cons.mp ha with rfl | haTail
      · rcases List.mem_cons.mp hb with rfl | hbTail
        · rfl
        · exact hHead b hbTail
      · rcases List.mem_cons.mp hb with rfl | hbTail
        · exact (hHead a haTail).symm
        · exact ih hTail haTail hbTail

/-- Singleton permutation orbit forces equality of the least and greatest prime
support points. -/
theorem minFac_eq_maxPrimeFactor_of_permutationCount_eq_one
    {n : ℕ} (hn : 1 < n)
    (hcount : primeFactorPermutationCount n = 1) :
    n.minFac = maxPrimeFactor n := by
  have hCanonical :=
    canonicalFactorLists_eq_of_permutationCount_eq_one hcount
  have hDescendingOnAscending :
      (Stripping.ascendingFactors n).SortedGE := by
    rw [hCanonical]
    exact Stripping.descendingFactors_sorted n
  have hPairwise :
      (Stripping.ascendingFactors n).Pairwise (· = ·) :=
    pairwise_eq_of_sortedLE_sortedGE
      (Stripping.ascendingFactors_sorted n)
      hDescendingOnAscending
  exact eq_of_mem_of_mem_of_pairwise_eq hPairwise
    (Stripping.minFac_mem_ascending hn)
    (Stripping.maxPrimeFactor_mem_ascending hn)

/-- Exact lower-extremum characterization: the distinct path-order count is one
if and only if the source is a prime power. -/
theorem primeFactorPermutationCount_eq_one_iff_primePower
    {n : ℕ} (hn : 1 < n) :
    primeFactorPermutationCount n = 1 ↔ IsPrimePow n := by
  constructor
  · intro hcount
    exact (PrimeSupport.MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER hn).mp
      (minFac_eq_maxPrimeFactor_of_permutationCount_eq_one hn hcount)
  · intro hPrimePower
    exact primePower_primeFactorPermutationCount_eq_one hPrimePower

/-- Ordered-prime-factorization cardinality is one exactly for prime powers. -/
theorem orderedPrimeFactorization_card_eq_one_iff_primePower
    (n : ℕ) [NeZero n] (hn : 1 < n) :
    Fintype.card (OrderedPrimeFactorization n) = 1 ↔ IsPrimePow n := by
  rw [orderedPrimeFactorization_card_eq_count]
  exact primeFactorPermutationCount_eq_one_iff_primePower hn

/-- Ordinary peel-path cardinality is one exactly for prime powers. -/
theorem peelPath_card_eq_one_iff_primePower
    (n : ℕ) [NeZero n] (hn : 1 < n) :
    Fintype.card (PeelPath n) = 1 ↔ IsPrimePow n := by
  rw [peelPath_card_eq_count]
  exact primeFactorPermutationCount_eq_one_iff_primePower hn

/-- Strict well-founded path cardinality is one exactly for prime powers. -/
theorem wellFoundedPeelPath_card_eq_one_iff_primePower
    (n : ℕ) [NeZero n] (hn : 1 < n) :
    Fintype.card (WellFoundedPeelPath n) = 1 ↔ IsPrimePow n := by
  rw [wellFoundedPeelPath_card_eq_count]
  exact primeFactorPermutationCount_eq_one_iff_primePower hn

/-- Complete ordinary-path uniqueness is equivalent to prime-power structure. -/
theorem all_peelPaths_equal_iff_primePower {n : ℕ} (hn : 1 < n) :
    (∀ left right : PeelPath n, left = right) ↔ IsPrimePow n := by
  constructor
  · intro hUnique
    have hPaths := hUnique (leastPeelPath hn) (greatestPeelPath hn)
    have hCanonical :
        Stripping.ascendingFactors n =
          Stripping.descendingFactors n := by
      exact congrArg PeelPath.factors hPaths
    have hDescendingOnAscending :
        (Stripping.ascendingFactors n).SortedGE := by
      rw [hCanonical]
      exact Stripping.descendingFactors_sorted n
    have hPairwise :
        (Stripping.ascendingFactors n).Pairwise (· = ·) :=
      pairwise_eq_of_sortedLE_sortedGE
        (Stripping.ascendingFactors_sorted n)
        hDescendingOnAscending
    have hEndpoints : n.minFac = maxPrimeFactor n :=
      eq_of_mem_of_mem_of_pairwise_eq hPairwise
        (Stripping.minFac_mem_ascending hn)
        (Stripping.maxPrimeFactor_mem_ascending hn)
    exact (PrimeSupport.MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER hn).mp
      hEndpoints
  · intro hPrimePower
    exact primePower_peelPath_unique hPrimePower

/-- Complete well-founded-certificate uniqueness is equivalent to prime-power
structure. -/
theorem all_wellFoundedPeelPaths_equal_iff_primePower
    {n : ℕ} (hn : 1 < n) :
    (∀ left right : WellFoundedPeelPath n, left = right) ↔
      IsPrimePow n := by
  constructor
  · intro hUnique
    have hPaths := hUnique
      (leastWellFoundedPeelPath hn)
      (greatestWellFoundedPeelPath hn)
    have hUnderlying :
        leastPeelPath hn = greatestPeelPath hn :=
      congrArg WellFoundedPeelPath.path hPaths
    exact all_peelPaths_equal_iff_primePower hn |>.mp fun left right => by
      have hLeft := wellFoundedPeelPath left
      have hRight := wellFoundedPeelPath right
      exact congrArg WellFoundedPeelPath.path
        (hUnique hLeft hRight)
  · intro hPrimePower
    exact primePower_wellFoundedPeelPath_unique hPrimePower

/-- Universal exact characterization of both count extrema and both complete
object-uniqueness surfaces. -/
def UniversalSharpPathCountExtremaTheory : Prop :=
  (∀ n : ℕ, 1 < n →
    (primeFactorPermutationCount n = 1 ↔ IsPrimePow n)) ∧
  (∀ n : ℕ, n ≠ 0 →
    (primeFactorPermutationCount n = Nat.factorial (Ω n) ↔ Squarefree n)) ∧
  (∀ n : ℕ, 1 < n →
    ((∀ left right : PeelPath n, left = right) ↔ IsPrimePow n)) ∧
  (∀ n : ℕ, 1 < n →
    ((∀ left right : WellFoundedPeelPath n, left = right) ↔
      IsPrimePow n))

/-- Zero-input exact-extrema root. -/
theorem MONSTER_THEOREM_SHARP_PATH_COUNT_EXTREMA_ROOT :
    UniversalSharpPathCountExtremaTheory := by
  exact ⟨fun _ hn => primeFactorPermutationCount_eq_one_iff_primePower hn,
    fun _ hn =>
      primeFactorPermutationCount_eq_factorial_iff_squarefree hn,
    fun _ hn => all_peelPaths_equal_iff_primePower hn,
    fun _ hn => all_wellFoundedPeelPaths_equal_iff_primePower hn⟩

/-- Capstone adjoining the exact lower-extremum converse to the sharp upper
extremum and the unconditional extremal-count package. -/
structure MonsterSharpExtremaTerminalPackage : Prop where
  sharpBoundsTerminal : MonsterSharpBoundsTerminalPackage
  exactExtrema : UniversalSharpPathCountExtremaTheory

/-- Strongest prepared unconditional exact-extrema root. -/
theorem MONSTER_THEOREM_SHARP_EXTREMA_TERMINAL_ROOT :
    MonsterSharpExtremaTerminalPackage where
  sharpBoundsTerminal := MONSTER_THEOREM_SHARP_BOUNDS_TERMINAL_ROOT
  exactExtrema := MONSTER_THEOREM_SHARP_PATH_COUNT_EXTREMA_ROOT

end Monster
end FactorExtrema
