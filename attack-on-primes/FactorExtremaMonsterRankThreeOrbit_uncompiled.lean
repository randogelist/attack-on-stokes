import FactorExtremaMonsterRankTwoExactOrbit_uncompiled

/-!
# Exact rank-three factor-extrema path-count classification

For a list of length three, the number of distinct orderings is determined by
its multiplicity shape:

* `3` equal entries: one ordering;
* multiplicities `2 + 1`: three orderings;
* three distinct entries: six orderings.

The canonical prime-factor list of a natural with `Ω n = 3` therefore has path
count exactly `1`, `3`, or `6`.  The existing exact extrema identify count one
with prime-power structure and count six with squarefree structure.  The middle
count three is consequently exactly the mixed multiplicity sector

`¬ IsPrimePow n ∧ ¬ Squarefree n`.

This produces a complete unconditional trichotomy for ordered prime
factorizations, ordinary peel paths, and strict well-founded peel paths at
arithmetic rank three.

The filename is deliberately marked `_uncompiled`.  Prepared source is not a
native work pass, final certification, database admission, published binary,
or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- Three equal entries have one distinct ordering. -/
theorem distinctPermutationCount_three_all_equal
    {α : Type*} [DecidableEq α] (a : α) :
    distinctPermutationCount [a, a, a] = 1 := by
  simp [distinctPermutationCount, List.permutations]

/-- A length-three list with multiplicity shape `2 + 1` has three distinct
orderings. -/
theorem distinctPermutationCount_three_two_one
    {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b) :
    distinctPermutationCount [a, a, b] = 3 := by
  simp [distinctPermutationCount, List.permutations, hab]

/-- The other placement of the repeated entry has the same count. -/
theorem distinctPermutationCount_three_one_two
    {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b) :
    distinctPermutationCount [a, b, a] = 3 := by
  simp [distinctPermutationCount, List.permutations, hab]

/-- A final placement of the repeated entry has the same count. -/
theorem distinctPermutationCount_three_two_tail
    {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b) :
    distinctPermutationCount [a, b, b] = 3 := by
  simp [distinctPermutationCount, List.permutations, hab]

/-- Three pairwise distinct entries have all `3! = 6` orderings. -/
theorem distinctPermutationCount_three_pairwise_distinct
    {α : Type*} [DecidableEq α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    distinctPermutationCount [a, b, c] = 6 := by
  have hNodup : ([a, b, c] : List α).Nodup := by
    simp [hab, hac, hbc]
  exact
    (distinctPermutationCount_eq_factorial_iff_nodup [a, b, c]).2
      hNodup

/-- Every length-three list has one, three, or six distinct orderings. -/
theorem distinctPermutationCount_three_trichotomy
    {α : Type*} [DecidableEq α] (a b c : α) :
    distinctPermutationCount [a, b, c] = 1 ∨
      distinctPermutationCount [a, b, c] = 3 ∨
      distinctPermutationCount [a, b, c] = 6 := by
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      exact Or.inl (distinctPermutationCount_three_all_equal a)
    · exact Or.inr <| Or.inl
        (distinctPermutationCount_three_two_one a c hac)
  · by_cases hac : a = c
    · subst c
      exact Or.inr <| Or.inl
        (distinctPermutationCount_three_one_two a b hab)
    · by_cases hbc : b = c
      · subst c
        exact Or.inr <| Or.inl
          (distinctPermutationCount_three_two_tail a b hab)
      · exact Or.inr <| Or.inr
          (distinctPermutationCount_three_pairwise_distinct
            a b c hab hac hbc)

/-- At arithmetic rank three, the distinct factor-order count is one, three, or
six. -/
theorem rankThree_permutationCount_trichotomy {n : ℕ}
    (hOmega : Ω n = 3) :
    primeFactorPermutationCount n = 1 ∨
      primeFactorPermutationCount n = 3 ∨
      primeFactorPermutationCount n = 6 := by
  have hLength : (Stripping.ascendingFactors n).length = 3 := by
    calc
      (Stripping.ascendingFactors n).length = Ω n :=
        Stripping.ascendingFactors_length n
      _ = 3 := hOmega
  rcases List.length_eq_three.mp hLength with
    ⟨a, b, c, hFactors⟩
  change distinctPermutationCount (Stripping.ascendingFactors n) = 1 ∨
    distinctPermutationCount (Stripping.ascendingFactors n) = 3 ∨
    distinctPermutationCount (Stripping.ascendingFactors n) = 6
  rw [hFactors]
  exact distinctPermutationCount_three_trichotomy a b c

/-- At rank three, count one is exactly prime-power structure. -/
theorem rankThree_permutationCount_eq_one_iff_primePower
    {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 3) :
    primeFactorPermutationCount n = 1 ↔ IsPrimePow n :=
  primeFactorPermutationCount_eq_one_iff_primePower_v2 hn

/-- At rank three, count six is exactly squarefree structure. -/
theorem rankThree_permutationCount_eq_six_iff_squarefree
    {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 3) :
    primeFactorPermutationCount n = 6 ↔ Squarefree n := by
  simpa [hOmega] using
    (primeFactorPermutationCount_eq_factorial_iff_squarefree
      (by omega : n ≠ 0))

/-- At rank three, the middle count three is exactly the mixed multiplicity
sector: neither prime power nor squarefree. -/
theorem rankThree_permutationCount_eq_three_iff_mixed
    {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 3) :
    primeFactorPermutationCount n = 3 ↔
      (¬IsPrimePow n ∧ ¬Squarefree n) := by
  constructor
  · intro hThree
    constructor
    · intro hPrimePower
      have hOne :=
        (rankThree_permutationCount_eq_one_iff_primePower
          hn hOmega).2 hPrimePower
      omega
    · intro hSquarefree
      have hSix :=
        (rankThree_permutationCount_eq_six_iff_squarefree
          hn hOmega).2 hSquarefree
      omega
  · rintro ⟨hNotPrimePower, hNotSquarefree⟩
    rcases rankThree_permutationCount_trichotomy hOmega with
      hOne | hThree | hSix
    · exact False.elim <| hNotPrimePower
        ((rankThree_permutationCount_eq_one_iff_primePower
          hn hOmega).1 hOne)
    · exact hThree
    · exact False.elim <| hNotSquarefree
        ((rankThree_permutationCount_eq_six_iff_squarefree
          hn hOmega).1 hSix)

/-- A rank-three nontrivial natural is not prime. -/
theorem rankThree_not_prime {n : ℕ} (hn : 1 < n)
    (hOmega : Ω n = 3) : ¬n.Prime := by
  intro hPrime
  have hRankOne := omega_eq_one_of_prime hPrime
  omega

/-- Complete exclusive structural trichotomy at rank three. -/
theorem rankThree_structural_trichotomy
    {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 3) :
    (IsPrimePow n ∧ ¬Squarefree n) ∨
      ((¬IsPrimePow n ∧ ¬Squarefree n)) ∨
      (Squarefree n ∧ ¬IsPrimePow n) := by
  rcases rankThree_permutationCount_trichotomy hOmega with
    hOne | hThree | hSix
  · have hPrimePower :=
      (rankThree_permutationCount_eq_one_iff_primePower
        hn hOmega).1 hOne
    exact Or.inl ⟨hPrimePower, fun hSquarefree => by
      have hSix :=
        (rankThree_permutationCount_eq_six_iff_squarefree
          hn hOmega).2 hSquarefree
      omega⟩
  · exact Or.inr <| Or.inl
      ((rankThree_permutationCount_eq_three_iff_mixed
        hn hOmega).1 hThree)
  · have hSquarefree :=
      (rankThree_permutationCount_eq_six_iff_squarefree
        hn hOmega).1 hSix
    exact Or.inr <| Or.inr ⟨hSquarefree, fun hPrimePower => by
      have hOne :=
        (rankThree_permutationCount_eq_one_iff_primePower
          hn hOmega).2 hPrimePower
      omega⟩

/-- Ordered-factorization cardinality is one, three, or six at rank three. -/
theorem rankThree_orderedPrimeFactorization_card_trichotomy
    (n : ℕ) [NeZero n] (hOmega : Ω n = 3) :
    Fintype.card (OrderedPrimeFactorization n) = 1 ∨
      Fintype.card (OrderedPrimeFactorization n) = 3 ∨
      Fintype.card (OrderedPrimeFactorization n) = 6 := by
  simpa [orderedPrimeFactorization_card_eq_count] using
    (rankThree_permutationCount_trichotomy hOmega)

/-- Ordinary-path cardinality is one, three, or six at rank three. -/
theorem rankThree_peelPath_card_trichotomy
    (n : ℕ) [NeZero n] (hOmega : Ω n = 3) :
    Fintype.card (PeelPath n) = 1 ∨
      Fintype.card (PeelPath n) = 3 ∨
      Fintype.card (PeelPath n) = 6 := by
  simpa [peelPath_card_eq_count] using
    (rankThree_permutationCount_trichotomy hOmega)

/-- Strict well-founded path cardinality is one, three, or six at rank three. -/
theorem rankThree_wellFoundedPeelPath_card_trichotomy
    (n : ℕ) [NeZero n] (hOmega : Ω n = 3) :
    Fintype.card (WellFoundedPeelPath n) = 1 ∨
      Fintype.card (WellFoundedPeelPath n) = 3 ∨
      Fintype.card (WellFoundedPeelPath n) = 6 := by
  simpa [wellFoundedPeelPath_card_eq_count] using
    (rankThree_permutationCount_trichotomy hOmega)

/-- Exact ordinary-path cardinality in the mixed rank-three sector. -/
theorem rankThree_mixed_peelPath_card_eq_three
    (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 3)
    (hMixed : ¬IsPrimePow n ∧ ¬Squarefree n) :
    Fintype.card (PeelPath n) = 3 := by
  rw [peelPath_card_eq_count]
  exact (rankThree_permutationCount_eq_three_iff_mixed
    hn hOmega).2 hMixed

/-- Exact ordinary-path cardinality in the squarefree rank-three sector. -/
theorem rankThree_squarefree_peelPath_card_eq_six
    (n : ℕ) [NeZero n] (hn : 1 < n) (hOmega : Ω n = 3)
    (hSquarefree : Squarefree n) :
    Fintype.card (PeelPath n) = 6 := by
  rw [peelPath_card_eq_count]
  exact (rankThree_permutationCount_eq_six_iff_squarefree
    hn hOmega).2 hSquarefree

/-- Universal rank-three path-count classification. -/
def UniversalRankThreePathOrbitTheory : Prop :=
  ∀ n : ℕ, 1 < n → Ω n = 3 →
    (primeFactorPermutationCount n = 1 ∨
      primeFactorPermutationCount n = 3 ∨
      primeFactorPermutationCount n = 6) ∧
    (primeFactorPermutationCount n = 1 ↔ IsPrimePow n) ∧
    (primeFactorPermutationCount n = 3 ↔
      (¬IsPrimePow n ∧ ¬Squarefree n)) ∧
    (primeFactorPermutationCount n = 6 ↔ Squarefree n) ∧
    ¬n.Prime

/-- Zero-input rank-three classification root. -/
theorem MONSTER_THEOREM_RANK_THREE_PATH_ORBIT_ROOT :
    UniversalRankThreePathOrbitTheory := by
  intro n hn hOmega
  exact ⟨rankThree_permutationCount_trichotomy hOmega,
    rankThree_permutationCount_eq_one_iff_primePower hn hOmega,
    rankThree_permutationCount_eq_three_iff_mixed hn hOmega,
    rankThree_permutationCount_eq_six_iff_squarefree hn hOmega,
    rankThree_not_prime hn hOmega⟩

/-- Capstone adjoining the exact rank-three count trichotomy to the exact
rank-two Boolean orbit package. -/
structure MonsterRankThreeOrbitTerminalPackage : Prop where
  rankTwoExactOrbitTerminal : MonsterRankTwoExactOrbitTerminalPackage
  rankThreeOrbit : UniversalRankThreePathOrbitTheory

/-- Strongest prepared unconditional rank-three orbit root. -/
theorem MONSTER_THEOREM_RANK_THREE_ORBIT_TERMINAL_ROOT :
    MonsterRankThreeOrbitTerminalPackage where
  rankTwoExactOrbitTerminal :=
    MONSTER_THEOREM_RANK_TWO_EXACT_ORBIT_TERMINAL_ROOT
  rankThreeOrbit := MONSTER_THEOREM_RANK_THREE_PATH_ORBIT_ROOT

end Monster
end FactorExtrema
