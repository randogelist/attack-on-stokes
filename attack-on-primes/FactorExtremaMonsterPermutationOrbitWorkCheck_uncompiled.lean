import FactorExtremaMonsterPermutationOrbit_uncompiled

/-!
# Uncompiled work check for the permutation-orbit classification

This target forces elaboration of both orbit conversion maps, their round-trip
laws, the three bundled equivalences, the canonical endpoint readouts, the
universal root, and the terminal capstone.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster
namespace PermutationOrbitWorkCheck

example {n : ℕ} (ordering : OrderedPrimeFactorization n) :
    PrimeFactorPermutationOrbit n :=
  ordering.toPermutationOrbit

example {n : ℕ} (hn : n ≠ 0)
    (orbit : PrimeFactorPermutationOrbit n) :
    OrderedPrimeFactorization n :=
  orbit.toOrderedPrimeFactorization hn

example {n : ℕ} (hn : n ≠ 0)
    (ordering : OrderedPrimeFactorization n) :
    ordering.toPermutationOrbit.toOrderedPrimeFactorization hn = ordering :=
  orderedPrimeFactorization_permutationOrbit_roundTrip hn ordering

example {n : ℕ} (hn : n ≠ 0)
    (orbit : PrimeFactorPermutationOrbit n) :
    (orbit.toOrderedPrimeFactorization hn).toPermutationOrbit = orbit :=
  permutationOrbit_orderedPrimeFactorization_roundTrip hn orbit

example (n : ℕ) (hn : n ≠ 0) :
    OrderedPrimeFactorization n ≃ PrimeFactorPermutationOrbit n :=
  orderedPrimeFactorizationPermutationOrbitEquiv n hn

example (n : ℕ) (hn : n ≠ 0) :
    PeelPath n ≃ PrimeFactorPermutationOrbit n :=
  peelPathPermutationOrbitEquiv n hn

example (n : ℕ) (hn : n ≠ 0) :
    WellFoundedPeelPath n ≃ PrimeFactorPermutationOrbit n :=
  wellFoundedPeelPathPermutationOrbitEquiv n hn

example {n : ℕ} (hn : 1 < n) :
    peelPathPermutationOrbitEquiv n (by omega) (leastPeelPath hn) =
      ascendingPermutationOrbit n :=
  leastPeelPath_toPermutationOrbit hn

example {n : ℕ} (hn : 1 < n) :
    peelPathPermutationOrbitEquiv n (by omega) (greatestPeelPath hn) =
      descendingPermutationOrbit n :=
  greatestPeelPath_toPermutationOrbit hn

example : UniversalPermutationOrbitIsomorphismTheory :=
  MONSTER_THEOREM_PERMUTATION_ORBIT_ISOMORPHISM_ROOT

example : MonsterPermutationOrbitTerminalPackage :=
  MONSTER_THEOREM_PERMUTATION_ORBIT_TERMINAL_ROOT

example : MonsterPathSupportTerminalPackage := by
  have h := MONSTER_THEOREM_PERMUTATION_ORBIT_TERMINAL_ROOT
  exact h.pathSupportTerminal

end PermutationOrbitWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.PrimeFactorPermutationOrbit
#check @FactorExtrema.Monster.OrderedPrimeFactorization.toPermutationOrbit
#check @FactorExtrema.Monster.PrimeFactorPermutationOrbit.toOrderedPrimeFactorization
#check @FactorExtrema.Monster.orderedPrimeFactorization_permutationOrbit_roundTrip
#check @FactorExtrema.Monster.permutationOrbit_orderedPrimeFactorization_roundTrip
#check @FactorExtrema.Monster.orderedPrimeFactorizationPermutationOrbitEquiv
#check @FactorExtrema.Monster.peelPathPermutationOrbitEquiv
#check @FactorExtrema.Monster.wellFoundedPeelPathPermutationOrbitEquiv
#check @FactorExtrema.Monster.ascendingPermutationOrbit
#check @FactorExtrema.Monster.descendingPermutationOrbit
#check @FactorExtrema.Monster.leastPeelPath_toPermutationOrbit
#check @FactorExtrema.Monster.greatestPeelPath_toPermutationOrbit
#check @FactorExtrema.Monster.UniversalPermutationOrbitIsomorphismTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_PERMUTATION_ORBIT_ISOMORPHISM_ROOT
#check @FactorExtrema.Monster.MonsterPermutationOrbitTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_PERMUTATION_ORBIT_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.OrderedPrimeFactorization.toPermutationOrbit
#print axioms FactorExtrema.Monster.PrimeFactorPermutationOrbit.toOrderedPrimeFactorization
#print axioms FactorExtrema.Monster.orderedPrimeFactorization_permutationOrbit_roundTrip
#print axioms FactorExtrema.Monster.permutationOrbit_orderedPrimeFactorization_roundTrip
#print axioms FactorExtrema.Monster.orderedPrimeFactorizationPermutationOrbitEquiv
#print axioms FactorExtrema.Monster.peelPathPermutationOrbitEquiv
#print axioms FactorExtrema.Monster.wellFoundedPeelPathPermutationOrbitEquiv
#print axioms FactorExtrema.Monster.leastPeelPath_toPermutationOrbit
#print axioms FactorExtrema.Monster.greatestPeelPath_toPermutationOrbit
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_PERMUTATION_ORBIT_ISOMORPHISM_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_PERMUTATION_ORBIT_TERMINAL_ROOT
