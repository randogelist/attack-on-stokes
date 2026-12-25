import Erdos687Jacobs.Spine.ConditionalClosure

open Filter
open scoped Asymptotics

namespace Erdos687Jacobs.Spine

/-- Remaining large primes after the initial small-prime sieve. -/
def d90UnionBoundLargePrimes (x z : ℕ) : Finset ℕ :=
  (Nat.primesLE x).filter (fun p => z < p)

/-- The part of the initial survivor set hit by the assigned class modulo p. -/
def d90UnionBoundResidueHits (S : Finset ℕ) (a : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  S.filter (fun n => n % p = a p % p)

/-- Finite union-bound receiver: if the total large-prime occupancy is
strictly smaller than the initial survivor set, one point avoids every
remaining assigned residue class. -/
theorem d90_unionBound_exists_avoiding_large_primes
    (S P : Finset ℕ) (a : ℕ → ℕ)
    (hbudget :
      (∑ p ∈ P, (d90UnionBoundResidueHits S a p).card) < S.card) :
    ∃ n ∈ S, ∀ p ∈ P, n % p ≠ a p % p := by
  classical
  let H : Finset ℕ := P.biUnion (fun p => d90UnionBoundResidueHits S a p)
  have hunion : H.card ≤ ∑ p ∈ P, (d90UnionBoundResidueHits S a p).card := by
    exact Finset.card_biUnion_le
  have hlt : H.card < S.card := lt_of_le_of_lt hunion hbudget
  by_contra hnone
  have hsub : S ⊆ H := by
    intro n hnS
    by_contra hnH
    have hAvoid : ∀ p ∈ P, n % p ≠ a p % p := by
      intro p hp hEq
      have hnH' : n ∉ P.biUnion (fun p => d90UnionBoundResidueHits S a p) := by
        simpa [H] using hnH
      apply hnH'
      exact Finset.mem_biUnion.mpr
        ⟨p, hp, Finset.mem_filter.mpr ⟨hnS, hEq⟩⟩
    exact hnone ⟨n, hnS, hAvoid⟩
  exact (not_le_of_gt hlt) (Finset.card_le_card hsub)

/-- Exact initial small-prime sifted set. Unlike an arbitrary supplied
survivor family, this set is determined solely by the interval and the
forbidden classes for primes up to the cutoff. -/
def d90UnionBoundInitialSurvivors (B z : ℕ → ℕ) (x : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 1 (B x)).filter (fun n =>
    ∀ p ∈ Nat.primesLE (z x), n % p ≠ a p % p)

/-- Initial-sieve parameters. The survivor set is fixed exactly as the
small-prime sifted interval; it cannot encode avoidance of large primes.
The growth field is the selected R1.H1 scale. -/
structure D90UnionBoundInput where
  bound : ℕ → ℕ
  cutoff : ℕ → ℕ
  cutoff_le : ∀ x, 2 ≤ x → cutoff x ≤ x
  growthExponent : ℝ
  growthExponent_nonneg : 0 ≤ growthExponent
  growth : (fun x : ℕ => (bound x : ℝ)) =O[atTop]
    (fun x : ℕ => (x : ℝ) * Real.log x ^ (2 : ℝ) *
      Real.log (Real.log x) ^ growthExponent)

/-- The union-bound route's remaining arithmetic estimate: after the initial
small-prime sieve, the sum of the occupancies of all remaining assigned
prime classes is strictly smaller than the initial survivor count. -/
def D90UnionBoundBudget (I : D90UnionBoundInput) : Prop :=
  ∀ x (hx : 2 ≤ x) (a : ℕ → ℕ),
    (∑ p ∈ d90UnionBoundLargePrimes x (I.cutoff x),
      (d90UnionBoundResidueHits (d90UnionBoundInitialSurvivors I.bound I.cutoff x a) a p).card) <
        (d90UnionBoundInitialSurvivors I.bound I.cutoff x a).card

/-- The finite union-bound receiver converts D90's aggregate occupancy
budget into the exact uniform survivor certificate required by D12. -/
def d12Input_of_unionBoundBudget
    (I : D90UnionBoundInput) (hD90 : D90UnionBoundBudget I) :
    D12Input := by
  refine
    { bound := I.bound
      survivors := ?_
      growthExponent := I.growthExponent
      growthExponent_nonneg := I.growthExponent_nonneg
      growth := I.growth }
  intro x hx a
  let S := d90UnionBoundInitialSurvivors I.bound I.cutoff x a
  let P := d90UnionBoundLargePrimes x (I.cutoff x)
  obtain ⟨n, hnS, hnLarge⟩ :=
    d90_unionBound_exists_avoiding_large_primes S P a (hD90 x hx a)
  have hnS' := Finset.mem_filter.mp hnS
  have hnBounds := Finset.mem_Icc.mp hnS'.1
  refine ⟨n, hnBounds.1, hnBounds.2, ?_⟩
  intro p hp
  rcases Nat.mem_primesLE.mp hp with ⟨hpx, hprime⟩
  by_cases hsmall : p ≤ I.cutoff x
  · have hpSmall : p ∈ Nat.primesLE (I.cutoff x) :=
      Nat.mem_primesLE.mpr ⟨hsmall, hprime⟩
    exact hnS'.2 p hpSmall
  · have hpLarge : p ∈ P :=
      Finset.mem_filter.mpr ⟨hp, Nat.lt_of_not_ge hsmall⟩
    exact hnLarge p hpLarge

/-- Frozen prime-arithmetic property PAP-687. It states directly
that, after the initial small-prime sieve, the total number of hits by
all remaining assigned prime residue classes is smaller than the
initial survivor population, uniformly in the cutoff and all labels. -/
structure PAP687 where
  initial : D90UnionBoundInput
  primeResidueBudget : D90UnionBoundBudget initial

/-- PAP-687 supplies the exact D12 finite survivor input. -/
def d12Input_of_PAP687 (P : PAP687) : D12Input :=
  d12Input_of_unionBoundBudget P.initial P.primeResidueBudget

/-- The frozen prime-arithmetic property implies the selected
Maier-Pomerance theorem through the already formal D12 receiver. -/
theorem conditional_maier_pomerance_of_PAP687
    (P : PAP687) :
    Erdos687Jacobs.LeftToSolve.ERDOS687_MAIER_POMERANCE :=
  conditional_maier_pomerance_of_D12 (d12Input_of_PAP687 P)


end Erdos687Jacobs.Spine
