import FactorExtremaMonsterMultinomial_uncompiled

/-!
# Uncompiled work check for the general multinomial count layer

This target forces elaboration of the arithmetic multinomial formula, the exact
statement of the isolated enumeration bridge, all three conditional cardinality
readouts, the universal consequence, and the conditional terminal package.

No bridge inhabitant is introduced.  The filename is deliberately marked
`_uncompiled`; no native Lean or Lake execution has been performed.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace MultinomialWorkCheck

example (n : ℕ) :
    primeFactorMultinomialCount n =
      (↑(Stripping.ascendingFactors n) : Multiset ℕ).countPerms :=
  primeFactorMultinomialCount_eq_countPerms n

example (n : ℕ) :
    primeFactorMultinomialCount n =
      (Ω n)! /
        n.factorization.prod (fun _ multiplicity => multiplicity!) :=
  primeFactorMultinomialCount_formula n

example :
    MultinomialEnumerationBridge ↔
      ∀ n : ℕ,
        primeFactorPermutationCount n =
          (Ω n)! /
            n.factorization.prod
              (fun _ multiplicity => multiplicity!) :=
  MULTINOMIAL_ENUMERATION_BRIDGE_IFF_EXPLICIT

example (bridge : MultinomialEnumerationBridge)
    (n : ℕ) [NeZero n] :
    Fintype.card (OrderedPrimeFactorization n) =
      (Ω n)! /
        n.factorization.prod (fun _ multiplicity => multiplicity!) :=
  orderedPrimeFactorization_card_eq_multinomial bridge n

example (bridge : MultinomialEnumerationBridge)
    (n : ℕ) [NeZero n] :
    Fintype.card (PeelPath n) =
      (Ω n)! /
        n.factorization.prod (fun _ multiplicity => multiplicity!) :=
  peelPath_card_eq_multinomial bridge n

example (bridge : MultinomialEnumerationBridge)
    (n : ℕ) [NeZero n] :
    Fintype.card (WellFoundedPeelPath n) =
      (Ω n)! /
        n.factorization.prod (fun _ multiplicity => multiplicity!) :=
  wellFoundedPeelPath_card_eq_multinomial bridge n

example (bridge : MultinomialEnumerationBridge)
    (n : ℕ) [NeZero n] :
    Fintype.card (OrderedPrimeFactorization n) =
        (Ω n)! /
          n.factorization.prod (fun _ multiplicity => multiplicity!) ∧
    Fintype.card (PeelPath n) =
        (Ω n)! /
          n.factorization.prod (fun _ multiplicity => multiplicity!) ∧
    Fintype.card (WellFoundedPeelPath n) =
        (Ω n)! /
          n.factorization.prod (fun _ multiplicity => multiplicity!) :=
  MULTINOMIAL_PATH_CARDINALITY_TRIPLE bridge n

example (bridge : MultinomialEnumerationBridge) :
    UniversalMultinomialPermutationCountTheory :=
  MONSTER_THEOREM_MULTINOMIAL_COUNT_FROM_BRIDGE bridge

example (bridge : MultinomialEnumerationBridge) :
    MonsterMultinomialConditionalPackage :=
  MONSTER_THEOREM_MULTINOMIAL_CONDITIONAL_ROOT bridge

end MultinomialWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.primeFactorMultinomialCount
#check @FactorExtrema.Monster.primeFactorMultinomialCount_eq_countPerms
#check @FactorExtrema.Monster.primeFactorMultinomialCount_formula
#check @FactorExtrema.Monster.MultinomialEnumerationBridge
#check @FactorExtrema.Monster.MULTINOMIAL_ENUMERATION_BRIDGE_IFF_EXPLICIT
#check @FactorExtrema.Monster.orderedPrimeFactorization_card_eq_multinomial
#check @FactorExtrema.Monster.peelPath_card_eq_multinomial
#check @FactorExtrema.Monster.wellFoundedPeelPath_card_eq_multinomial
#check @FactorExtrema.Monster.MULTINOMIAL_PATH_CARDINALITY_TRIPLE
#check @FactorExtrema.Monster.UniversalMultinomialPermutationCountTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_MULTINOMIAL_COUNT_FROM_BRIDGE
#check @FactorExtrema.Monster.MonsterMultinomialConditionalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_MULTINOMIAL_CONDITIONAL_ROOT

#print axioms FactorExtrema.Monster.primeFactorMultinomialCount_eq_countPerms
#print axioms FactorExtrema.Monster.primeFactorMultinomialCount_formula
#print axioms FactorExtrema.Monster.MULTINOMIAL_ENUMERATION_BRIDGE_IFF_EXPLICIT
#print axioms FactorExtrema.Monster.orderedPrimeFactorization_card_eq_multinomial
#print axioms FactorExtrema.Monster.peelPath_card_eq_multinomial
#print axioms FactorExtrema.Monster.wellFoundedPeelPath_card_eq_multinomial
#print axioms FactorExtrema.Monster.MULTINOMIAL_PATH_CARDINALITY_TRIPLE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_MULTINOMIAL_COUNT_FROM_BRIDGE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_MULTINOMIAL_CONDITIONAL_ROOT
