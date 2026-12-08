import FactorExtremaMonsterFiniteOrbit_uncompiled

/-!
# Uncompiled work check for finite path enumeration

This target forces elaboration of the finite permutation enumeration, its
membership characterization, all transported `Fintype` instances and cardinal
identities, the finite equivalences, the factorial bound, the universal root,
and the terminal capstone.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace FiniteOrbitWorkCheck

example {n : ℕ} {factors : List ℕ} :
    factors ∈ primeFactorPermutationFinset n ↔
      List.Perm factors (Stripping.ascendingFactors n) :=
  mem_primeFactorPermutationFinset

example (n : ℕ) :
    PrimeFactorPermutationOrbit n ≃
      PrimeFactorPermutationFiniteOrbit n :=
  permutationOrbitFiniteEquiv n

example (n : ℕ) :
    Fintype.card (PrimeFactorPermutationFiniteOrbit n) =
      primeFactorPermutationCount n :=
  finitePermutationOrbit_card_eq_count n

example (n : ℕ) :
    Fintype.card (PrimeFactorPermutationOrbit n) =
      primeFactorPermutationCount n :=
  permutationOrbit_card_eq_count n

example (n : ℕ) [NeZero n] :
    Fintype.card (OrderedPrimeFactorization n) =
      primeFactorPermutationCount n :=
  orderedPrimeFactorization_card_eq_count n

example (n : ℕ) [NeZero n] :
    Fintype.card (PeelPath n) = primeFactorPermutationCount n :=
  peelPath_card_eq_count n

example (n : ℕ) [NeZero n] :
    Fintype.card (WellFoundedPeelPath n) =
      primeFactorPermutationCount n :=
  wellFoundedPeelPath_card_eq_count n

example (n : ℕ) (hn : n ≠ 0) :
    OrderedPrimeFactorization n ≃
      PrimeFactorPermutationFiniteOrbit n :=
  orderedPrimeFactorizationFiniteOrbitEquiv n hn

example (n : ℕ) (hn : n ≠ 0) :
    PeelPath n ≃ PrimeFactorPermutationFiniteOrbit n :=
  peelPathFiniteOrbitEquiv n hn

example (n : ℕ) (hn : n ≠ 0) :
    WellFoundedPeelPath n ≃
      PrimeFactorPermutationFiniteOrbit n :=
  wellFoundedPeelPathFiniteOrbitEquiv n hn

example (n : ℕ) : 0 < primeFactorPermutationCount n :=
  primeFactorPermutationCount_pos n

example (n : ℕ) :
    primeFactorPermutationCount n ≤ Nat.factorial (Ω n) :=
  primeFactorPermutationCount_le_factorial n

example : UniversalFinitePathEnumerationTheory :=
  MONSTER_THEOREM_FINITE_PATH_ENUMERATION_ROOT

example : MonsterFiniteOrbitTerminalPackage :=
  MONSTER_THEOREM_FINITE_ORBIT_TERMINAL_ROOT

example : MonsterPermutationOrbitTerminalPackage := by
  have h := MONSTER_THEOREM_FINITE_ORBIT_TERMINAL_ROOT
  exact h.permutationOrbitTerminal

end FiniteOrbitWorkCheck
end Monster
end FactorExtrema

#synth Fintype (FactorExtrema.Monster.PrimeFactorPermutationFiniteOrbit 1)
#synth Fintype (FactorExtrema.Monster.PrimeFactorPermutationOrbit 1)
#synth Fintype (FactorExtrema.Monster.OrderedPrimeFactorization 1)
#synth Fintype (FactorExtrema.Monster.PeelPath 1)
#synth Fintype (FactorExtrema.Monster.WellFoundedPeelPath 1)

#check @FactorExtrema.Monster.primeFactorPermutationFinset
#check @FactorExtrema.Monster.mem_primeFactorPermutationFinset
#check @FactorExtrema.Monster.PrimeFactorPermutationFiniteOrbit
#check @FactorExtrema.Monster.permutationOrbitFiniteEquiv
#check @FactorExtrema.Monster.primeFactorPermutationCount
#check @FactorExtrema.Monster.finitePermutationOrbit_card_eq_count
#check @FactorExtrema.Monster.primeFactorPermutationFiniteOrbitFintype
#check @FactorExtrema.Monster.primeFactorPermutationOrbitFintype
#check @FactorExtrema.Monster.permutationOrbit_card_eq_count
#check @FactorExtrema.Monster.orderedPrimeFactorizationFintype
#check @FactorExtrema.Monster.peelPathFintype
#check @FactorExtrema.Monster.wellFoundedPeelPathFintype
#check @FactorExtrema.Monster.orderedPrimeFactorization_card_eq_count
#check @FactorExtrema.Monster.peelPath_card_eq_count
#check @FactorExtrema.Monster.wellFoundedPeelPath_card_eq_count
#check @FactorExtrema.Monster.orderedPrimeFactorizationFiniteOrbitEquiv
#check @FactorExtrema.Monster.peelPathFiniteOrbitEquiv
#check @FactorExtrema.Monster.wellFoundedPeelPathFiniteOrbitEquiv
#check @FactorExtrema.Monster.primeFactorPermutationCount_pos
#check @FactorExtrema.Monster.primeFactorPermutationCount_le_factorial
#check @FactorExtrema.Monster.UniversalFinitePathEnumerationTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_FINITE_PATH_ENUMERATION_ROOT
#check @FactorExtrema.Monster.MonsterFiniteOrbitTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_FINITE_ORBIT_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.mem_primeFactorPermutationFinset
#print axioms FactorExtrema.Monster.permutationOrbitFiniteEquiv
#print axioms FactorExtrema.Monster.finitePermutationOrbit_card_eq_count
#print axioms FactorExtrema.Monster.permutationOrbit_card_eq_count
#print axioms FactorExtrema.Monster.orderedPrimeFactorization_card_eq_count
#print axioms FactorExtrema.Monster.peelPath_card_eq_count
#print axioms FactorExtrema.Monster.wellFoundedPeelPath_card_eq_count
#print axioms FactorExtrema.Monster.orderedPrimeFactorizationFiniteOrbitEquiv
#print axioms FactorExtrema.Monster.peelPathFiniteOrbitEquiv
#print axioms FactorExtrema.Monster.wellFoundedPeelPathFiniteOrbitEquiv
#print axioms FactorExtrema.Monster.primeFactorPermutationCount_pos
#print axioms FactorExtrema.Monster.primeFactorPermutationCount_le_factorial
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_FINITE_PATH_ENUMERATION_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_FINITE_ORBIT_TERMINAL_ROOT
