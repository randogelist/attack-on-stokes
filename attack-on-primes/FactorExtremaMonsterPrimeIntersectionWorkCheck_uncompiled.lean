import FactorExtremaMonsterPrimeIntersection_uncompiled

/-!
# Uncompiled work check for the prime intersection of path-count extrema

This target forces elaboration of the singleton canonical factor list of a
prime, rank-one readout, direct primality recovery from rank one, the exact
prime-power/squarefree intersection, all three finite-cardinality
specializations, both uniqueness-plus-factorial characterizations, and the
terminal prime-intersection root.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace PrimeIntersectionWorkCheck

example {n : ℕ} (hn : n.Prime) :
    Stripping.ascendingFactors n = [n] :=
  prime_ascendingFactors_eq_singleton hn

example {n : ℕ} (hn : n.Prime) : Ω n = 1 :=
  omega_eq_one_of_prime hn

example {n : ℕ} (hn : n.Prime) :
    primeFactorPermutationCount n = 1 :=
  primeFactorPermutationCount_eq_one_of_prime hn

example {n : ℕ} (hn : n.Prime) :
    primeFactorPermutationCount n = 1 ∧
      primeFactorPermutationCount n = Nat.factorial (Ω n) :=
  prime_attains_both_path_count_extrema hn

example {n : ℕ} (hn : 1 < n) : 0 < Ω n :=
  omega_pos_of_one_lt hn

example {n : ℕ} (hn : 1 < n)
    (hOne : primeFactorPermutationCount n = 1)
    (hFactorial : primeFactorPermutationCount n = Nat.factorial (Ω n)) :
    Ω n = 1 :=
  omega_eq_one_of_count_extrema hn hOne hFactorial

example {n : ℕ} (hn : 1 < n) (hOmega : Ω n = 1) :
    n.Prime :=
  prime_of_omega_eq_one hn hOmega

example {n : ℕ} (hn : 1 < n) :
    (primeFactorPermutationCount n = 1 ∧
      primeFactorPermutationCount n = Nat.factorial (Ω n)) ↔ n.Prime :=
  primeFactorPermutationCount_both_extrema_iff_prime hn

example {n : ℕ} (hn : 1 < n) :
    (IsPrimePow n ∧ Squarefree n) ↔ n.Prime :=
  primePower_and_squarefree_iff_prime hn

example (n : ℕ) [NeZero n] (hn : 1 < n) :
    (Fintype.card (OrderedPrimeFactorization n) = 1 ∧
      Fintype.card (OrderedPrimeFactorization n) = Nat.factorial (Ω n)) ↔
      n.Prime :=
  orderedPrimeFactorization_card_both_extrema_iff_prime n hn

example (n : ℕ) [NeZero n] (hn : 1 < n) :
    (Fintype.card (PeelPath n) = 1 ∧
      Fintype.card (PeelPath n) = Nat.factorial (Ω n)) ↔ n.Prime :=
  peelPath_card_both_extrema_iff_prime n hn

example (n : ℕ) [NeZero n] (hn : 1 < n) :
    (Fintype.card (WellFoundedPeelPath n) = 1 ∧
      Fintype.card (WellFoundedPeelPath n) = Nat.factorial (Ω n)) ↔
      n.Prime :=
  wellFoundedPeelPath_card_both_extrema_iff_prime n hn

example (n : ℕ) [NeZero n] (hn : 1 < n) :
    ((∀ left right : PeelPath n, left = right) ∧
      Fintype.card (PeelPath n) = Nat.factorial (Ω n)) ↔ n.Prime :=
  peelPath_unique_and_factorial_card_iff_prime n hn

example (n : ℕ) [NeZero n] (hn : 1 < n) :
    ((∀ left right : WellFoundedPeelPath n, left = right) ∧
      Fintype.card (WellFoundedPeelPath n) = Nat.factorial (Ω n)) ↔
      n.Prime :=
  wellFoundedPeelPath_unique_and_factorial_card_iff_prime n hn

example : UniversalPrimeExtremaIntersectionTheory :=
  MONSTER_THEOREM_PRIME_EXTREMA_INTERSECTION_ROOT

example : MonsterPrimeIntersectionTerminalPackage :=
  MONSTER_THEOREM_PRIME_INTERSECTION_TERMINAL_ROOT

example : MonsterSharpExtremaTerminalPackageV2 := by
  have h := MONSTER_THEOREM_PRIME_INTERSECTION_TERMINAL_ROOT
  exact h.sharpExtremaTerminal

end PrimeIntersectionWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.prime_ascendingFactors_eq_singleton
#check @FactorExtrema.Monster.omega_eq_one_of_prime
#check @FactorExtrema.Monster.primeFactorPermutationCount_eq_one_of_prime
#check @FactorExtrema.Monster.prime_attains_both_path_count_extrema
#check @FactorExtrema.Monster.omega_pos_of_one_lt
#check @FactorExtrema.Monster.omega_eq_one_of_count_extrema
#check @FactorExtrema.Monster.prime_of_omega_eq_one
#check @FactorExtrema.Monster.prime_of_path_count_extrema
#check @FactorExtrema.Monster.primeFactorPermutationCount_both_extrema_iff_prime
#check @FactorExtrema.Monster.primePower_and_squarefree_iff_prime
#check @FactorExtrema.Monster.orderedPrimeFactorization_card_both_extrema_iff_prime
#check @FactorExtrema.Monster.peelPath_card_both_extrema_iff_prime
#check @FactorExtrema.Monster.wellFoundedPeelPath_card_both_extrema_iff_prime
#check @FactorExtrema.Monster.peelPath_unique_and_factorial_card_iff_prime
#check @FactorExtrema.Monster.wellFoundedPeelPath_unique_and_factorial_card_iff_prime
#check @FactorExtrema.Monster.UniversalPrimeExtremaIntersectionTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_PRIME_EXTREMA_INTERSECTION_ROOT
#check @FactorExtrema.Monster.MonsterPrimeIntersectionTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_PRIME_INTERSECTION_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.prime_ascendingFactors_eq_singleton
#print axioms FactorExtrema.Monster.omega_eq_one_of_prime
#print axioms FactorExtrema.Monster.primeFactorPermutationCount_eq_one_of_prime
#print axioms FactorExtrema.Monster.prime_attains_both_path_count_extrema
#print axioms FactorExtrema.Monster.omega_pos_of_one_lt
#print axioms FactorExtrema.Monster.omega_eq_one_of_count_extrema
#print axioms FactorExtrema.Monster.prime_of_omega_eq_one
#print axioms FactorExtrema.Monster.prime_of_path_count_extrema
#print axioms FactorExtrema.Monster.primeFactorPermutationCount_both_extrema_iff_prime
#print axioms FactorExtrema.Monster.primePower_and_squarefree_iff_prime
#print axioms FactorExtrema.Monster.orderedPrimeFactorization_card_both_extrema_iff_prime
#print axioms FactorExtrema.Monster.peelPath_card_both_extrema_iff_prime
#print axioms FactorExtrema.Monster.wellFoundedPeelPath_card_both_extrema_iff_prime
#print axioms FactorExtrema.Monster.peelPath_unique_and_factorial_card_iff_prime
#print axioms FactorExtrema.Monster.wellFoundedPeelPath_unique_and_factorial_card_iff_prime
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_PRIME_EXTREMA_INTERSECTION_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_PRIME_INTERSECTION_TERMINAL_ROOT
