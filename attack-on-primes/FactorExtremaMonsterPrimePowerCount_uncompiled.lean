import FactorExtremaMonsterSquarefreeCount_uncompiled
import Mathlib.Data.Nat.Factors

/-!
# Exact singleton path count in the prime-power sector

If `n = p^k` with `p` prime and `k > 0`, then the canonical prime-factor list is
`List.replicate k p`.  Any list permuting a constant replicate is equal to that
replicate.  Consequently the canonical permutation orbit is a singleton, every
ordinary peel path is equal to every other, every strict well-founded
certificate is equal to every other, and all three finite spaces have
cardinality one.

This complements the squarefree factorial sector with the opposite extremal
case of complete multiplicity collapse.

The filename is deliberately marked `_uncompiled`.  Prepared source is not a
native work pass, final certification, database admission, published binary,
or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster

/-- A list permuting a constant replicate is the replicate itself. -/
theorem eq_replicate_of_perm_replicate {α : Type*}
    {factors : List α} {k : ℕ} {a : α}
    (hperm : List.Perm factors (List.replicate k a)) :
    factors = List.replicate k a := by
  apply List.eq_replicate_iff.mpr
  constructor
  · simpa using hperm.length_eq
  · intro b hb
    exact List.eq_of_mem_replicate (hperm.subset hb)

/-- The canonical ascending factor list of a prime power is a constant
replicate. -/
theorem primePower_ascendingFactors_eq_replicate {n : ℕ}
    (hn : IsPrimePow n) :
    ∃ (p k : ℕ), p.Prime ∧ 0 < k ∧
      Stripping.ascendingFactors n = List.replicate k p := by
  rcases hn with ⟨p, k, hp, hk, rfl⟩
  refine ⟨p, k, hp.nat_prime, hk, ?_⟩
  simpa [Stripping.ascendingFactors] using
    hp.nat_prime.primeFactorsList_pow k

/-- Any factor ordering in a prime-power orbit is the canonical ascending
ordering. -/
theorem primePower_factor_order_unique {n : ℕ}
    (hn : IsPrimePow n) {factors : List ℕ}
    (hperm : List.Perm factors (Stripping.ascendingFactors n)) :
    factors = Stripping.ascendingFactors n := by
  rcases primePower_ascendingFactors_eq_replicate hn with
    ⟨p, k, hp, hk, hcanonical⟩
  have hreplicate : List.Perm factors (List.replicate k p) := by
    simpa [hcanonical] using hperm
  calc
    factors = List.replicate k p :=
      eq_replicate_of_perm_replicate hreplicate
    _ = Stripping.ascendingFactors n := hcanonical.symm

/-- The finite permutation orbit of a prime power is a singleton. -/
theorem primePower_primeFactorPermutationFinset_eq_singleton
    {n : ℕ} (hn : IsPrimePow n) :
    primeFactorPermutationFinset n =
      {Stripping.ascendingFactors n} := by
  ext factors
  rw [mem_primeFactorPermutationFinset, Finset.mem_singleton]
  constructor
  · intro hperm
    exact primePower_factor_order_unique hn hperm
  · intro hEq
    rw [hEq]

/-- Exact number of distinct factor orders in the prime-power sector. -/
theorem primePower_primeFactorPermutationCount_eq_one
    {n : ℕ} (hn : IsPrimePow n) :
    primeFactorPermutationCount n = 1 := by
  rw [primeFactorPermutationCount,
    primePower_primeFactorPermutationFinset_eq_singleton hn]
  simp

/-- Any two ordinary peel paths of a prime power are equal as complete
objects. -/
theorem primePower_peelPath_unique {n : ℕ}
    (hn : IsPrimePow n) (left right : PeelPath n) :
    left = right := by
  have hleft : left.factors = Stripping.ascendingFactors n :=
    primePower_factor_order_unique hn
      (primeFactorList_perm_ascending
        left.factors_prod left.factors_prime)
  have hright : right.factors = Stripping.ascendingFactors n :=
    primePower_factor_order_unique hn
      (primeFactorList_perm_ascending
        right.factors_prod right.factors_prime)
  have hFactors : left.factors = right.factors :=
    hleft.trans hright.symm
  apply peelPath_eq_of_data_eq hFactors
  calc
    left.residuals = suffixProducts left.factors := left.residuals_eq
    _ = suffixProducts right.factors := by rw [hFactors]
    _ = right.residuals := right.residuals_eq.symm

/-- Any two strict well-founded peel certificates of a prime power are equal as
complete objects. -/
theorem primePower_wellFoundedPeelPath_unique {n : ℕ}
    (hn : IsPrimePow n)
    (left right : WellFoundedPeelPath n) :
    left = right := by
  apply wellFoundedPeelPath_eq_of_path_eq
  exact primePower_peelPath_unique hn left.path right.path

/-- Ordered-factorization cardinality is one in the prime-power sector. -/
theorem primePower_orderedPrimeFactorization_card_eq_one
    (n : ℕ) [NeZero n] (hn : IsPrimePow n) :
    Fintype.card (OrderedPrimeFactorization n) = 1 := by
  rw [orderedPrimeFactorization_card_eq_count,
    primePower_primeFactorPermutationCount_eq_one hn]

/-- Ordinary peel-path cardinality is one in the prime-power sector. -/
theorem primePower_peelPath_card_eq_one
    (n : ℕ) [NeZero n] (hn : IsPrimePow n) :
    Fintype.card (PeelPath n) = 1 := by
  rw [peelPath_card_eq_count,
    primePower_primeFactorPermutationCount_eq_one hn]

/-- Strict well-founded path cardinality is one in the prime-power sector. -/
theorem primePower_wellFoundedPeelPath_card_eq_one
    (n : ℕ) [NeZero n] (hn : IsPrimePow n) :
    Fintype.card (WellFoundedPeelPath n) = 1 := by
  rw [wellFoundedPeelPath_card_eq_count,
    primePower_primeFactorPermutationCount_eq_one hn]

/-- Exact cardinality triple in the prime-power sector. -/
theorem PRIME_POWER_PATH_CARDINALITY_TRIPLE
    (n : ℕ) [NeZero n] (hn : IsPrimePow n) :
    Fintype.card (OrderedPrimeFactorization n) = 1 ∧
    Fintype.card (PeelPath n) = 1 ∧
    Fintype.card (WellFoundedPeelPath n) = 1 :=
  ⟨primePower_orderedPrimeFactorization_card_eq_one n hn,
    primePower_peelPath_card_eq_one n hn,
    primePower_wellFoundedPeelPath_card_eq_one n hn⟩

/-- Universal singleton-count theorem in the prime-power sector. -/
def UniversalPrimePowerPermutationCountTheory : Prop :=
  ∀ n : ℕ, IsPrimePow n →
    primeFactorPermutationCount n = 1

/-- Universal object-level uniqueness theorem in the prime-power sector. -/
def UniversalPrimePowerPathUniquenessTheory : Prop :=
  ∀ n : ℕ, IsPrimePow n →
    (∀ left right : PeelPath n, left = right) ∧
    (∀ left right : WellFoundedPeelPath n, left = right)

/-- Zero-input prime-power singleton-count root. -/
theorem MONSTER_THEOREM_PRIME_POWER_COUNT_ROOT :
    UniversalPrimePowerPermutationCountTheory := by
  intro n hn
  exact primePower_primeFactorPermutationCount_eq_one hn

/-- Zero-input prime-power path-uniqueness root. -/
theorem MONSTER_THEOREM_PRIME_POWER_PATH_UNIQUENESS_ROOT :
    UniversalPrimePowerPathUniquenessTheory := by
  intro n hn
  exact ⟨primePower_peelPath_unique hn,
    primePower_wellFoundedPeelPath_unique hn⟩

/-- Capstone adjoining the exact prime-power singleton sector to the exact
squarefree factorial sector. -/
structure MonsterExtremalCountTerminalPackage : Prop where
  squarefreeTerminal : MonsterSquarefreeCountTerminalPackage
  primePowerCount : UniversalPrimePowerPermutationCountTheory
  primePowerUniqueness : UniversalPrimePowerPathUniquenessTheory

/-- Strongest prepared unconditional extremal-count root. -/
theorem MONSTER_THEOREM_EXTREMAL_COUNT_TERMINAL_ROOT :
    MonsterExtremalCountTerminalPackage where
  squarefreeTerminal := MONSTER_THEOREM_SQUAREFREE_COUNT_TERMINAL_ROOT
  primePowerCount := MONSTER_THEOREM_PRIME_POWER_COUNT_ROOT
  primePowerUniqueness :=
    MONSTER_THEOREM_PRIME_POWER_PATH_UNIQUENESS_ROOT

end Monster
end FactorExtrema
