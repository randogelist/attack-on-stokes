import FactorExtremaMonsterPathIsomorphism_uncompiled

/-!
# Uncompiled work check for the peel-path isomorphism

This target forces elaboration of the path/factorization and
path/well-founded conversion maps, all round-trip laws, the three bundled
equivalences, both universal proposition wrappers, and the terminal capstone.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace PathIsomorphismWorkCheck

example {n : ℕ} (ordering : OrderedPrimeFactorization n) :
    ordering.factors.length = Ω n :=
  ordering.length_eq_omega

example {n : ℕ} (ordering : OrderedPrimeFactorization n) :
    ordering.toPeelPath.factors = ordering.factors :=
  rfl

example {n : ℕ} (path : PeelPath n) :
    path.toOrderedPrimeFactorization.factors = path.factors :=
  rfl

example {n : ℕ} (ordering : OrderedPrimeFactorization n) :
    ordering.toPeelPath.toOrderedPrimeFactorization = ordering :=
  orderedPrimeFactorization_roundTrip ordering

example {n : ℕ} (path : PeelPath n) :
    path.toOrderedPrimeFactorization.toPeelPath = path :=
  peelPath_roundTrip path

example {n : ℕ} (path : PeelPath n) :
    (wellFoundedPeelPath path).path = path :=
  peelPath_wellFounded_roundTrip path

example {n : ℕ} (path : WellFoundedPeelPath n) :
    wellFoundedPeelPath path.path = path :=
  wellFoundedPeelPath_roundTrip path

example {n : ℕ} (ordering : OrderedPrimeFactorization n) :
    ordering.toWellFoundedPeelPath.toOrderedPrimeFactorization = ordering :=
  orderedPrimeFactorization_wellFounded_roundTrip ordering

example {n : ℕ} (path : WellFoundedPeelPath n) :
    path.toOrderedPrimeFactorization.toWellFoundedPeelPath = path :=
  wellFoundedPeelPath_factorization_roundTrip path

example (n : ℕ) :
    PeelPath n ≃ OrderedPrimeFactorization n :=
  peelPathOrderedPrimeFactorizationEquiv n

example (n : ℕ) :
    PeelPath n ≃ WellFoundedPeelPath n :=
  peelPathWellFoundedEquiv n

example (n : ℕ) :
    WellFoundedPeelPath n ≃ OrderedPrimeFactorization n :=
  wellFoundedPeelPathOrderedPrimeFactorizationEquiv n

example : UniversalPeelPathFactorizationIsomorphism :=
  MONSTER_THEOREM_PEEL_PATH_FACTORIZATION_ISOMORPHISM_ROOT

example : UniversalFullPeelPathIsomorphismTheory :=
  MONSTER_THEOREM_FULL_PEEL_PATH_ISOMORPHISM_ROOT

example : MonsterPathIsomorphismTerminalPackage :=
  MONSTER_THEOREM_PATH_ISOMORPHISM_TERMINAL_ROOT

example : MonsterAllPathsTerminalPackage := by
  have h := MONSTER_THEOREM_PATH_ISOMORPHISM_TERMINAL_ROOT
  exact h.allPathsTerminal

end PathIsomorphismWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.OrderedPrimeFactorization
#check @FactorExtrema.Monster.OrderedPrimeFactorization.length_eq_omega
#check @FactorExtrema.Monster.OrderedPrimeFactorization.toPeelPath
#check @FactorExtrema.Monster.OrderedPrimeFactorization.toWellFoundedPeelPath
#check @FactorExtrema.Monster.PeelPath.toOrderedPrimeFactorization
#check @FactorExtrema.Monster.WellFoundedPeelPath.toOrderedPrimeFactorization
#check @FactorExtrema.Monster.orderedPrimeFactorization_roundTrip
#check @FactorExtrema.Monster.peelPath_roundTrip
#check @FactorExtrema.Monster.peelPath_wellFounded_roundTrip
#check @FactorExtrema.Monster.wellFoundedPeelPath_roundTrip
#check @FactorExtrema.Monster.orderedPrimeFactorization_wellFounded_roundTrip
#check @FactorExtrema.Monster.wellFoundedPeelPath_factorization_roundTrip
#check @FactorExtrema.Monster.peelPathOrderedPrimeFactorizationEquiv
#check @FactorExtrema.Monster.peelPathWellFoundedEquiv
#check @FactorExtrema.Monster.wellFoundedPeelPathOrderedPrimeFactorizationEquiv
#check @FactorExtrema.Monster.UniversalPeelPathFactorizationIsomorphism
#check @FactorExtrema.Monster.UniversalFullPeelPathIsomorphismTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_PEEL_PATH_FACTORIZATION_ISOMORPHISM_ROOT
#check @FactorExtrema.Monster.MONSTER_THEOREM_FULL_PEEL_PATH_ISOMORPHISM_ROOT
#check @FactorExtrema.Monster.MonsterPathIsomorphismTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_PATH_ISOMORPHISM_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.OrderedPrimeFactorization.length_eq_omega
#print axioms FactorExtrema.Monster.OrderedPrimeFactorization.toPeelPath
#print axioms FactorExtrema.Monster.OrderedPrimeFactorization.toWellFoundedPeelPath
#print axioms FactorExtrema.Monster.orderedPrimeFactorization_roundTrip
#print axioms FactorExtrema.Monster.peelPath_roundTrip
#print axioms FactorExtrema.Monster.peelPath_wellFounded_roundTrip
#print axioms FactorExtrema.Monster.wellFoundedPeelPath_roundTrip
#print axioms FactorExtrema.Monster.orderedPrimeFactorization_wellFounded_roundTrip
#print axioms FactorExtrema.Monster.wellFoundedPeelPath_factorization_roundTrip
#print axioms FactorExtrema.Monster.peelPathOrderedPrimeFactorizationEquiv
#print axioms FactorExtrema.Monster.peelPathWellFoundedEquiv
#print axioms FactorExtrema.Monster.wellFoundedPeelPathOrderedPrimeFactorizationEquiv
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_PEEL_PATH_FACTORIZATION_ISOMORPHISM_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_FULL_PEEL_PATH_ISOMORPHISM_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_PATH_ISOMORPHISM_TERMINAL_ROOT
