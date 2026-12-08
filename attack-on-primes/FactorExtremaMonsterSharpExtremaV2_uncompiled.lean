import FactorExtremaMonsterSharpBounds_uncompiled

/-!
# Exact lower and upper extrema of the factor-extrema path count

The sharp-bounds layer proves that the factorial upper bound is attained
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

This V2 file supersedes the earlier unregistered
`FactorExtremaMonsterSharpExtrema_uncompiled.lean` draft.  The filename is
marked `_uncompiled`.  Prepared source is not a native work pass, final
certification, database admission, published binary, or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- A finite permutation orbit of cardinality one has identical ascending and
descending canonical representatives. -/
theorem canonicalFactorLists_eq_of_permutationCount_eq_one_v2 {n : ℕ}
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
  rw [hsingleton] at hAscending hDescending
  have hAscendingEq : Stripping.ascendingFactors n = factors := by
    simpa using hAscending
  have hDescendingEq : Stripping.descendingFactors n = factors := by
    simpa using hDescending
  exact hAscendingEq.trans hDescendingEq.symm

/-- A natural-number list sorted in both directions is pairwise equality. -/
theorem pairwise_eq_of_sortedLE_sortedGE_v2 {factors : List ℕ}
    (hle : factors.SortedLE) (hge : factors.SortedGE) :
    factors.Pairwise (· = ·) := by
  have combine :
      ∀ l : List ℕ,
        l.Pairwise (· ≤ ·) →
        l.Pairwise (· ≥ ·) →
        l.Pairwise (· = ·) := by
    intro l
    induction l with
    | nil =>
        intro _ _
        simp
    | cons head tail ih =>
        intro hlePair hgePair
        rcases List.pairwise_cons.mp hlePair with
          ⟨hHeadLE, hTailLE⟩
        rcases List.pairwise_cons.mp hgePair with
          ⟨hHeadGE, hTailGE⟩
        exact List.pairwise_cons.mpr ⟨
          (fun b hb => Nat.le_antisymm
            (hHeadLE b hb) (hHeadGE b hb)),
          ih hTailLE hTailGE⟩
  exact combine factors hle.pairwise hge.pairwise

/-- Any two members of a pairwise-equality list are equal. -/
theorem eq_of_mem_of_mem_of_pairwise_eq_v2 {α : Type*}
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
theorem minFac_eq_maxPrimeFactor_of_permutationCount_eq_one_v2
    {n : ℕ} (hn : 1 < n)
    (hcount : primeFactorPermutationCount n = 1) :
    n.minFac = maxPrimeFactor n := by
  have hCanonical :=
    canonicalFactorLists_eq_of_permutationCount_eq_one_v2 hcount
  have hDescendingOnAscending :
      (Stripping.ascendingFactors n).SortedGE := by
    rw [hCanonical]
    exact Stripping.descendingFactors_sorted n
  have hPairwise :
      (Stripping.ascendingFactors n).Pairwise (· = ·) :=
    pairwise_eq_of_sortedLE_sortedGE_v2
      (Stripping.ascendingFactors_sorted n)
      hDescendingOnAscending
  exact eq_of_mem_of_mem_of_pairwise_eq_v2 hPairwise
    (Stripping.minFac_mem_ascending hn)
    (Stripping.maxPrimeFactor_mem_ascending hn)

/-- Exact lower-extremum characterization: the distinct path-order count is one
if and only if the source is a prime power. -/
theorem primeFactorPermutationCount_eq_one_iff_primePower_v2
    {n : ℕ} (hn : 1 < n) :
    primeFactorPermutationCount n = 1 ↔ IsPrimePow n := by
  constructor
  · intro hcount
    exact (PrimeSupport.MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER hn).mp
      (minFac_eq_maxPrimeFactor_of_permutationCount_eq_one_v2 hn hcount)
  · intro hPrimePower
    exact primePower_primeFactorPermutationCount_eq_one hPrimePower

/-- Ordered-prime-factorization cardinality is one exactly for prime powers. -/
theorem orderedPrimeFactorization_card_eq_one_iff_primePower_v2
    (n : ℕ) [NeZero n] (hn : 1 < n) :
    Fintype.card (OrderedPrimeFactorization n) = 1 ↔ IsPrimePow n := by
  rw [orderedPrimeFactorization_card_eq_count]
  exact primeFactorPermutationCount_eq_one_iff_primePower_v2 hn

/-- Ordinary peel-path cardinality is one exactly for prime powers. -/
theorem peelPath_card_eq_one_iff_primePower_v2
    (n : ℕ) [NeZero n] (hn : 1 < n) :
    Fintype.card (PeelPath n) = 1 ↔ IsPrimePow n := by
  rw [peelPath_card_eq_count]
  exact primeFactorPermutationCount_eq_one_iff_primePower_v2 hn

/-- Strict well-founded path cardinality is one exactly for prime powers. -/
theorem wellFoundedPeelPath_card_eq_one_iff_primePower_v2
    (n : ℕ) [NeZero n] (hn : 1 < n) :
    Fintype.card (WellFoundedPeelPath n) = 1 ↔ IsPrimePow n := by
  rw [wellFoundedPeelPath_card_eq_count]
  exact primeFactorPermutationCount_eq_one_iff_primePower_v2 hn

/-- Complete ordinary-path uniqueness is equivalent to prime-power structure. -/
theorem all_peelPaths_equal_iff_primePower_v2 {n : ℕ} (hn : 1 < n) :
    (∀ left right : PeelPath n, left = right) ↔ IsPrimePow n := by
  constructor
  · intro hUnique
    have hPaths := hUnique (leastPeelPath hn) (greatestPeelPath hn)
    have hCanonical :=
      congrArg (fun path : PeelPath n => path.factors) hPaths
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
    exact (PrimeSupport.MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER hn).mp
      hEndpoints
  · intro hPrimePower
    exact primePower_peelPath_unique hPrimePower

/-- Complete well-founded-certificate uniqueness is equivalent to prime-power
structure. -/
theorem all_wellFoundedPeelPaths_equal_iff_primePower_v2
    {n : ℕ} (hn : 1 < n) :
    (∀ left right : WellFoundedPeelPath n, left = right) ↔
      IsPrimePow n := by
  constructor
  · intro hUnique
    apply (all_peelPaths_equal_iff_primePower_v2 hn).mp
    intro left right
    have h := hUnique (wellFoundedPeelPath left)
      (wellFoundedPeelPath right)
    simpa using congrArg
      (fun path : WellFoundedPeelPath n => path.path) h
  · intro hPrimePower
    exact primePower_wellFoundedPeelPath_unique hPrimePower

/-- Universal exact characterization of both count extrema and both complete
object-uniqueness surfaces. -/
def UniversalSharpPathCountExtremaTheoryV2 : Prop :=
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
theorem MONSTER_THEOREM_SHARP_PATH_COUNT_EXTREMA_ROOT_V2 :
    UniversalSharpPathCountExtremaTheoryV2 := by
  exact ⟨fun _ hn => primeFactorPermutationCount_eq_one_iff_primePower_v2 hn,
    fun _ hn =>
      primeFactorPermutationCount_eq_factorial_iff_squarefree hn,
    fun _ hn => all_peelPaths_equal_iff_primePower_v2 hn,
    fun _ hn => all_wellFoundedPeelPaths_equal_iff_primePower_v2 hn⟩

/-- Capstone adjoining the exact lower-extremum converse to the sharp upper
extremum and the unconditional extremal-count package. -/
structure MonsterSharpExtremaTerminalPackageV2 : Prop where
  sharpBoundsTerminal : MonsterSharpBoundsTerminalPackage
  exactExtrema : UniversalSharpPathCountExtremaTheoryV2

/-- Strongest prepared unconditional exact-extrema root. -/
theorem MONSTER_THEOREM_SHARP_EXTREMA_TERMINAL_ROOT_V2 :
    MonsterSharpExtremaTerminalPackageV2 where
  sharpBoundsTerminal := MONSTER_THEOREM_SHARP_BOUNDS_TERMINAL_ROOT
  exactExtrema := MONSTER_THEOREM_SHARP_PATH_COUNT_EXTREMA_ROOT_V2

end Monster
end FactorExtrema
