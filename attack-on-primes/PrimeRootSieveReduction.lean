import PrimeRootDensity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union

/-!
# Finite reduction of nonroot counting to prime pairs

This module proves the combinatorial part of the sieve route. A small
predecessor contributes at most one selected successor. A large predecessor
has a successor of the form `2 * k * p + 1`, with `k` bounded by the chosen
cutoff. The final finite inequality requires no analytic sieve hypothesis.

The uniform analytic estimates for the resulting prime-pair counts are
still a separate obligation. In particular, this module does not supply
`NonrootSieveCountingBound`.
-/

open scoped BigOperators

namespace PrimeSeedAdmissibility

/-- Odd-prime inputs whose linear-form value is also prime and at most `X`.
The condition does not assert that this value is the selected least factor. -/
def primePairSeedsUpTo (X k : ℕ) : Finset ℕ :=
  (oddPrimesUpTo X).filter
    (fun p => Nat.Prime (2 * k * p + 1) ∧ 2 * k * p + 1 ≤ X)

def primePairCount (X k : ℕ) : ℕ := (primePairSeedsUpTo X k).card

theorem mem_primePairSeedsUpTo {p X k : ℕ} :
    p ∈ primePairSeedsUpTo X k ↔
      (p ≤ X ∧ Nat.Prime p ∧ 3 ≤ p) ∧
        Nat.Prime (2 * k * p + 1) ∧ 2 * k * p + 1 ≤ X := by
  simp only [primePairSeedsUpTo, Finset.mem_filter, mem_oddPrimesUpTo]

/-- Every selected successor of an odd prime has the required linear form. -/
theorem primeStep_eq_two_mul_add_one
    {p : ℕ} (hp : Nat.Prime p) (hp_three : 3 ≤ p) :
    ∃ k : ℕ, 1 ≤ k ∧ primeStep p = 2 * k * p + 1 := by
  have hadm := MERSENNE_SEED_CANONICAL_PRIME_SUCCESSOR hp hp_three
  obtain ⟨k, hk⟩ := hadm.progression
  have hq_one : 1 ≤ primeStep p := hadm.prime.one_lt.le
  have heq : primeStep p = 2 * k * p + 1 := by
    calc
      primeStep p = (primeStep p - 1) + 1 := by omega
      _ = (2 * p) * k + 1 := by rw [hk]
      _ = 2 * k * p + 1 := by ring
  refine ⟨k, ?_, heq⟩
  have hq_two := hadm.prime.two_le
  by_contra hk0
  have : k = 0 := by omega
  simp only [this, mul_zero, zero_mul, zero_add] at heq
  omega

/-- An exact finite cover behind the small/large predecessor split.
The cutoff ensures that a predecessor above `Y` has multiplier at most `K`. -/
theorem primeNonrootsUpTo_subset_sieve_cover
    (X Y K : ℕ) (hcut : X ≤ 2 * (Y + 1) * (K + 1)) :
    primeNonrootsUpTo X ⊆
      (oddPrimesUpTo Y).image primeStep ∪
        (Finset.range (K + 1)).biUnion
          (fun k => (primePairSeedsUpTo X k).image (fun p => 2 * k * p + 1)) := by
  classical
  intro q hq
  obtain ⟨hqX, hqprime, hq_three, p, hp, hp_three, hpq⟩ :=
    mem_primeNonrootsUpTo.mp hq
  by_cases hpY : p ≤ Y
  · apply Finset.mem_union.mpr
    exact Or.inl (Finset.mem_image.mpr
      ⟨p, mem_oddPrimesUpTo.mpr ⟨hpY, hp, hp_three⟩, hpq⟩)
  · obtain ⟨k, hk_one, hk⟩ := primeStep_eq_two_mul_add_one hp hp_three
    have hqform : q = 2 * k * p + 1 := hpq.symm.trans hk
    have hYp : Y + 1 ≤ p := by omega
    have hkK : k ≤ K := by
      by_contra hnot
      have hKk : K + 1 ≤ k := by omega
      have hmul : 2 * (Y + 1) * (K + 1) ≤ 2 * p * k :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hYp) hKk
      have hcomm : 2 * p * k = 2 * k * p := by ring
      rw [hcomm] at hmul
      omega
    have hpX : p ≤ X := by
      have hgt := primeStep_gt hp
      rw [hpq] at hgt
      omega
    have hpair : p ∈ primePairSeedsUpTo X k := by
      apply mem_primePairSeedsUpTo.mpr
      exact ⟨⟨hpX, hp, hp_three⟩, hqform ▸ hqprime, hqform ▸ hqX⟩
    apply Finset.mem_union.mpr
    apply Or.inr
    apply Finset.mem_biUnion.mpr
    refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_image.mpr ⟨p, hpair, hqform.symm⟩

/-- The unconditional finite counting reduction. Analytic prime-pair bounds
can be applied to the sum on the right without changing the selected map. -/
theorem nonrootCount_le_small_predecessors_add_primePairs
    (X Y K : ℕ) (hcut : X ≤ 2 * (Y + 1) * (K + 1)) :
    nonrootCount X ≤ oddPrimeCount Y +
      ∑ k ∈ Finset.range (K + 1), primePairCount X k := by
  classical
  have hcover := primeNonrootsUpTo_subset_sieve_cover X Y K hcut
  calc
    nonrootCount X ≤
        ((oddPrimesUpTo Y).image primeStep ∪
          (Finset.range (K + 1)).biUnion
            (fun k => (primePairSeedsUpTo X k).image (fun p => 2 * k * p + 1))).card :=
      Finset.card_le_card hcover
    _ ≤ ((oddPrimesUpTo Y).image primeStep).card +
        ((Finset.range (K + 1)).biUnion
          (fun k => (primePairSeedsUpTo X k).image (fun p => 2 * k * p + 1))).card :=
      Finset.card_union_le _ _
    _ ≤ (oddPrimesUpTo Y).card +
        ∑ k ∈ Finset.range (K + 1), (primePairSeedsUpTo X k).card := by
      apply Nat.add_le_add Finset.card_image_le
      exact Finset.card_biUnion_le.trans
        (Finset.sum_le_sum (fun k _ => Finset.card_image_le))
    _ = oddPrimeCount Y + ∑ k ∈ Finset.range (K + 1), primePairCount X k := rfl

end PrimeSeedAdmissibility
