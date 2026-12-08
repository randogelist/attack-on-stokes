import FactorExtremaMonsterPrimePowerCount_uncompiled
import Mathlib.Data.Multiset.Dedup

/-!
# Sharp extremal bounds for factor-extrema path counts

The finite-orbit layer gives

`1 ≤ primeFactorPermutationCount n ≤ Nat.factorial (Ω n)`.

This module identifies the upper equality case exactly.  Deduplication preserves
the full length of a list precisely when that list is noduplicated;
`List.permutations` is noduplicated precisely when the original list is; and,
for nonzero naturals, the canonical prime-factor list is noduplicated precisely
when the number is squarefree.

Hence the factorial upper bound is attained if and only if `n` is squarefree.
The already proved prime-power sector supplies an unconditional lower-extremal
family with count one.

The filename is deliberately marked `_uncompiled`.  Prepared source is not a
native work pass, final certification, database admission, published binary,
or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- Deduplicating a list preserves its length exactly when the list is
noduplicated. -/
theorem toFinset_card_eq_length_iff_nodup
    {α : Type*} [DecidableEq α] (l : List α) :
    l.toFinset.card = l.length ↔ l.Nodup := by
  simpa using
    (Multiset.toFinset_card_eq_card_iff_nodup
      (l : Multiset α))

/-- The number of distinct permutations reaches the raw factorial count exactly
when the source list has no repeated entries. -/
theorem distinctPermutationCount_eq_factorial_iff_nodup
    {α : Type*} [DecidableEq α] (l : List α) :
    distinctPermutationCount l = Nat.factorial (l.length) ↔ l.Nodup := by
  calc
    distinctPermutationCount l = Nat.factorial (l.length) ↔
        l.permutations.toFinset.card = l.permutations.length := by
      rw [distinctPermutationCount, List.length_permutations]
    _ ↔ l.permutations.Nodup :=
      toFinset_card_eq_length_iff_nodup l.permutations
    _ ↔ l.Nodup := List.nodup_permutations_iff

/-- Universal positive lower bound and factorial upper bound. -/
theorem primeFactorPermutationCount_bounds (n : ℕ) :
    1 ≤ primeFactorPermutationCount n ∧
      primeFactorPermutationCount n ≤ Nat.factorial (Ω n) := by
  exact ⟨primeFactorPermutationCount_pos n,
    primeFactorPermutationCount_le_factorial n⟩

/-- For nonzero `n`, the factorial upper bound is attained exactly in the
squarefree sector. -/
theorem primeFactorPermutationCount_eq_factorial_iff_squarefree
    {n : ℕ} (hn : n ≠ 0) :
    primeFactorPermutationCount n = Nat.factorial (Ω n) ↔
      Squarefree n := by
  have hcount :=
    distinctPermutationCount_eq_factorial_iff_nodup
      (Stripping.ascendingFactors n)
  rw [Stripping.ascendingFactors_length] at hcount
  calc
    primeFactorPermutationCount n = Nat.factorial (Ω n) ↔
        (Stripping.ascendingFactors n).Nodup := by
      simpa [primeFactorPermutationCount,
        distinctPermutationCount] using hcount
    _ ↔ Squarefree n := by
      simpa [Stripping.ascendingFactors] using
        (Nat.squarefree_iff_nodup_primeFactorsList hn).symm

/-- Outside the squarefree sector the factorial upper bound is strict. -/
theorem primeFactorPermutationCount_lt_factorial_of_not_squarefree
    {n : ℕ} (hn : n ≠ 0) (hnot : ¬Squarefree n) :
    primeFactorPermutationCount n < Nat.factorial (Ω n) := by
  apply lt_of_le_of_ne (primeFactorPermutationCount_le_factorial n)
  intro heq
  exact hnot
    ((primeFactorPermutationCount_eq_factorial_iff_squarefree hn).mp heq)

/-- Ordered-factorization cardinality attains the upper bound exactly for
squarefree nonzero naturals. -/
theorem orderedPrimeFactorization_card_eq_factorial_iff_squarefree
    (n : ℕ) [NeZero n] :
    Fintype.card (OrderedPrimeFactorization n) = Nat.factorial (Ω n) ↔
      Squarefree n := by
  rw [orderedPrimeFactorization_card_eq_count]
  exact primeFactorPermutationCount_eq_factorial_iff_squarefree
    (NeZero.ne n)

/-- Ordinary path cardinality attains the upper bound exactly for squarefree
nonzero naturals. -/
theorem peelPath_card_eq_factorial_iff_squarefree
    (n : ℕ) [NeZero n] :
    Fintype.card (PeelPath n) = Nat.factorial (Ω n) ↔ Squarefree n := by
  rw [peelPath_card_eq_count]
  exact primeFactorPermutationCount_eq_factorial_iff_squarefree
    (NeZero.ne n)

/-- Strict well-founded path cardinality attains the upper bound exactly for
squarefree nonzero naturals. -/
theorem wellFoundedPeelPath_card_eq_factorial_iff_squarefree
    (n : ℕ) [NeZero n] :
    Fintype.card (WellFoundedPeelPath n) = Nat.factorial (Ω n) ↔
      Squarefree n := by
  rw [wellFoundedPeelPath_card_eq_count]
  exact primeFactorPermutationCount_eq_factorial_iff_squarefree
    (NeZero.ne n)

/-- The lower bound is attained throughout the prime-power sector. -/
theorem primePower_attains_lower_path_bound
    {n : ℕ} (hn : IsPrimePow n) :
    primeFactorPermutationCount n = 1 :=
  primePower_primeFactorPermutationCount_eq_one hn

/-- Universal sharp upper-extremum classification. -/
def UniversalSharpPathCountBoundsTheory : Prop :=
  (∀ n : ℕ,
    1 ≤ primeFactorPermutationCount n ∧
      primeFactorPermutationCount n ≤ Nat.factorial (Ω n)) ∧
  (∀ n : ℕ, n ≠ 0 →
    (primeFactorPermutationCount n = Nat.factorial (Ω n) ↔
      Squarefree n)) ∧
  (∀ n : ℕ, IsPrimePow n →
    primeFactorPermutationCount n = 1)

/-- Zero-input sharp-bounds root. -/
theorem MONSTER_THEOREM_SHARP_PATH_COUNT_BOUNDS_ROOT :
    UniversalSharpPathCountBoundsTheory := by
  exact ⟨primeFactorPermutationCount_bounds,
    fun _ hn =>
      primeFactorPermutationCount_eq_factorial_iff_squarefree hn,
    fun _ hn => primePower_attains_lower_path_bound hn⟩

/-- Capstone adjoining the exact upper-extremum classification to both exact
extremal sectors. -/
structure MonsterSharpBoundsTerminalPackage : Prop where
  extremalCountTerminal : MonsterExtremalCountTerminalPackage
  sharpBounds : UniversalSharpPathCountBoundsTheory

/-- Strongest prepared unconditional sharp-bounds root. -/
theorem MONSTER_THEOREM_SHARP_BOUNDS_TERMINAL_ROOT :
    MonsterSharpBoundsTerminalPackage where
  extremalCountTerminal := MONSTER_THEOREM_EXTREMAL_COUNT_TERMINAL_ROOT
  sharpBounds := MONSTER_THEOREM_SHARP_PATH_COUNT_BOUNDS_ROOT

end Monster
end FactorExtrema
