import Erdos687Jacobs.Spine.ConditionalClosure

open Filter
open scoped Asymptotics

namespace Erdos687Jacobs.Spine

/-- Remaining large primes after the initial small-prime sieve. -/
def d90LargePrimes (x z : ℕ) : Finset ℕ :=
  (Nat.primesLE x).filter (fun p => z < p)

/-- The part of the initial survivor set hit by the assigned class modulo p. -/
def d90ResidueHits (S : Finset ℕ) (a : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  S.filter (fun n => n % p = a p % p)

/-- Finite union-bound receiver: if the total large-prime occupancy is
strictly smaller than the initial survivor set, one point avoids every
remaining assigned residue class. -/
theorem d90_exists_avoiding_large_primes
    (S P : Finset ℕ) (a : ℕ → ℕ)
    (hbudget :
      (∑ p ∈ P, (d90ResidueHits S a p).card) < S.card) :
    ∃ n ∈ S, ∀ p ∈ P, n % p ≠ a p % p := by
  classical
  let H : Finset ℕ := P.biUnion (fun p => d90ResidueHits S a p)
  have hunion : H.card ≤ ∑ p ∈ P, (d90ResidueHits S a p).card := by
    exact Finset.card_biUnion_le
  have hlt : H.card < S.card := lt_of_le_of_lt hunion hbudget
  by_contra hnone
  have hsub : S ⊆ H := by
    intro n hnS
    by_contra hnH
    have hAvoid : ∀ p ∈ P, n % p ≠ a p % p := by
      intro p hp hEq
      have hnH' : n ∉ P.biUnion (fun p => d90ResidueHits S a p) := by
        simpa [H] using hnH
      apply hnH'
      exact Finset.mem_biUnion.mpr
        ⟨p, hp, Finset.mem_filter.mpr ⟨hnS, hEq⟩⟩
    exact hnone ⟨n, hnS, hAvoid⟩
  exact (not_le_of_gt hlt) (Finset.card_le_card hsub)

/-- Initial-sieve data, separated from the remaining large-prime
multi-occupancy estimate. The growth field is the already selected
R1.H1 scale needed by the parent endpoint. -/
structure D90InitialSurvivorData where
  bound : ℕ → ℕ
  cutoff : ℕ → ℕ
  cutoff_le : ∀ x, 2 ≤ x → cutoff x ≤ x
  survivors : ∀ (x : ℕ), 2 ≤ x → (a : ℕ → ℕ) → Finset ℕ
  survivors_in_range : ∀ (x : ℕ) (hx : 2 ≤ x) (a : ℕ → ℕ) (n : ℕ),
    n ∈ survivors x hx a → 1 ≤ n ∧ n ≤ bound x
  avoid_small : ∀ (x : ℕ) (hx : 2 ≤ x) (a : ℕ → ℕ) (n : ℕ),
    n ∈ survivors x hx a →
      ∀ p ∈ Nat.primesLE (cutoff x), n % p ≠ a p % p
  growthExponent : ℝ
  growthExponent_nonneg : 0 ≤ growthExponent
  growth : (fun x : ℕ => (bound x : ℝ)) =O[atTop]
    (fun x : ℕ => (x : ℝ) * Real.log x ^ (2 : ℝ) *
      Real.log (Real.log x) ^ growthExponent)

/-- D90's sole remaining arithmetic estimate: after the initial
small-prime sieve, the sum of the occupancies of all remaining assigned
prime classes is strictly smaller than the initial survivor count. -/
def D90LargePrimeBudget (I : D90InitialSurvivorData) : Prop :=
  ∀ x (hx : 2 ≤ x) (a : ℕ → ℕ),
    (∑ p ∈ d90LargePrimes x (I.cutoff x),
      (d90ResidueHits (I.survivors x hx a) a p).card) <
        (I.survivors x hx a).card

/-- Conditional D95/D100 attempt. This is the one deliberately admitted
analytic endpoint: prove the aggregate large-prime occupancy estimate
from the weighted CRT/Fourier discrepancy machinery. No other part of
the D90-to-D12 transfer is admitted. -/
theorem d95_d100_large_prime_budget
    (I : D90InitialSurvivorData) : D90LargePrimeBudget I := by
  sorry

/-- The finite union-bound receiver converts D90's aggregate occupancy
budget into the exact uniform survivor certificate required by D12. -/
theorem d12Input_of_d90
    (I : D90InitialSurvivorData) (hD90 : D90LargePrimeBudget I) :
    D12Input := by
  refine
    { bound := I.bound
      survivors := ?_
      growthExponent := I.growthExponent
      growthExponent_nonneg := I.growthExponent_nonneg
      growth := I.growth }
  intro x hx a
  let S := I.survivors x hx a
  let P := d90LargePrimes x (I.cutoff x)
  obtain ⟨n, hnS, hnLarge⟩ :=
    d90_exists_avoiding_large_primes S P a (hD90 x hx a)
  have hnBounds := I.survivors_in_range x hx a n hnS
  refine ⟨n, hnBounds.1, hnBounds.2, ?_⟩
  intro p hp
  rcases Nat.mem_primesLE.mp hp with ⟨hpx, hprime⟩
  by_cases hsmall : p ≤ I.cutoff x
  · have hpSmall : p ∈ Nat.primesLE (I.cutoff x) :=
      Nat.mem_primesLE.mpr ⟨hsmall, hprime⟩
    exact I.avoid_small x hx a n hnS p hpSmall
  · have hpLarge : p ∈ P :=
      Finset.mem_filter.mpr ⟨hp, Nat.lt_of_not_ge hsmall⟩
    exact hnLarge p hpLarge

/-- The serious D12 proof attempt, conditional only on the explicit
initial-sieve source data and the single D95/D100 arithmetic endpoint. -/
theorem d12_conditional_attempt
    (I : D90InitialSurvivorData) : D12Input :=
  d12Input_of_d90 I (d95_d100_large_prime_budget I)

end Erdos687Jacobs.Spine
