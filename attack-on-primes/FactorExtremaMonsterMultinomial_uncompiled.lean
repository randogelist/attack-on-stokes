import FactorExtremaMonsterPrimePowerCount_uncompiled
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# General multinomial path count: exact arithmetic and isolated bridge

The factorization coordinate already determines the expected number of
distinct prime-factor orderings:

`(Ω n)! / ∏ p, (n.factorization p)!`.

This module proves that arithmetic identity for the canonical multinomial
quantity.  The remaining combinatorial statement is isolated as the explicit
proposition `MultinomialEnumerationBridge`, asserting that the deduplicated
`List.permutations` enumeration has that cardinality.

No inhabitant of the bridge is postulated or manufactured here.  All exact
path-cardinality consequences consume it as an explicit hypothesis.  Thus this
module is a conditional formal closure of the general multinomial count, while
the squarefree factorial and prime-power singleton sectors remain
unconditional.

The filename is deliberately marked `_uncompiled`.  Prepared source is not a
native work pass, final certification, database admission, published binary,
or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- Canonical multinomial quantity attached to the prime-exponent vector of
`n`. -/
def primeFactorMultinomialCount (n : ℕ) : ℕ :=
  n.factorization.multinomial

/-- The factorization multinomial is the `Multiset.countPerms` quantity of the
canonical prime-factor multiset. -/
theorem primeFactorMultinomialCount_eq_countPerms (n : ℕ) :
    primeFactorMultinomialCount n =
      (↑(Stripping.ascendingFactors n) : Multiset ℕ).countPerms := by
  have h := congrArg Finsupp.multinomial
    (Nat.factorization_eq_primeFactorsList_multiset n)
  simpa [primeFactorMultinomialCount, Stripping.ascendingFactors,
    Multiset.countPerms] using h

/-- Closed arithmetic formula for the canonical multinomial quantity. -/
theorem primeFactorMultinomialCount_formula (n : ℕ) :
    primeFactorMultinomialCount n =
      (Ω n)! /
        n.factorization.prod (fun _ multiplicity => multiplicity!) := by
  change
    (n.factorization.sum (fun _ multiplicity => multiplicity))! /
        n.factorization.prod (fun _ multiplicity => multiplicity!) =
      (Ω n)! /
        n.factorization.prod (fun _ multiplicity => multiplicity!)
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization]

/-- The one remaining general combinatorial bridge: deduplicating the raw list
of permutations computes the factorization multinomial. -/
def MultinomialEnumerationBridge : Prop :=
  ∀ n : ℕ,
    primeFactorPermutationCount n =
      primeFactorMultinomialCount n

/-- Pointwise expanded form of the bridge. -/
theorem MULTINOMIAL_ENUMERATION_BRIDGE_IFF_EXPLICIT :
    MultinomialEnumerationBridge ↔
      ∀ n : ℕ,
        primeFactorPermutationCount n =
          (Ω n)! /
            n.factorization.prod
              (fun _ multiplicity => multiplicity!) := by
  constructor
  · intro bridge n
    calc
      primeFactorPermutationCount n =
          primeFactorMultinomialCount n := bridge n
      _ = (Ω n)! /
          n.factorization.prod
            (fun _ multiplicity => multiplicity!) :=
        primeFactorMultinomialCount_formula n
  · intro explicit n
    calc
      primeFactorPermutationCount n =
          (Ω n)! /
            n.factorization.prod
              (fun _ multiplicity => multiplicity!) := explicit n
      _ = primeFactorMultinomialCount n :=
        (primeFactorMultinomialCount_formula n).symm

/-- Ordered-factorization cardinality under the explicit enumeration bridge. -/
theorem orderedPrimeFactorization_card_eq_multinomial
    (bridge : MultinomialEnumerationBridge)
    (n : ℕ) [NeZero n] :
    Fintype.card (OrderedPrimeFactorization n) =
      (Ω n)! /
        n.factorization.prod (fun _ multiplicity => multiplicity!) := by
  calc
    Fintype.card (OrderedPrimeFactorization n) =
        primeFactorPermutationCount n :=
      orderedPrimeFactorization_card_eq_count n
    _ = primeFactorMultinomialCount n := bridge n
    _ = (Ω n)! /
        n.factorization.prod (fun _ multiplicity => multiplicity!) :=
      primeFactorMultinomialCount_formula n

/-- Ordinary peel-path cardinality under the explicit enumeration bridge. -/
theorem peelPath_card_eq_multinomial
    (bridge : MultinomialEnumerationBridge)
    (n : ℕ) [NeZero n] :
    Fintype.card (PeelPath n) =
      (Ω n)! /
        n.factorization.prod (fun _ multiplicity => multiplicity!) := by
  calc
    Fintype.card (PeelPath n) = primeFactorPermutationCount n :=
      peelPath_card_eq_count n
    _ = primeFactorMultinomialCount n := bridge n
    _ = (Ω n)! /
        n.factorization.prod (fun _ multiplicity => multiplicity!) :=
      primeFactorMultinomialCount_formula n

/-- Strict well-founded path cardinality under the explicit enumeration
bridge. -/
theorem wellFoundedPeelPath_card_eq_multinomial
    (bridge : MultinomialEnumerationBridge)
    (n : ℕ) [NeZero n] :
    Fintype.card (WellFoundedPeelPath n) =
      (Ω n)! /
        n.factorization.prod (fun _ multiplicity => multiplicity!) := by
  calc
    Fintype.card (WellFoundedPeelPath n) =
        primeFactorPermutationCount n :=
      wellFoundedPeelPath_card_eq_count n
    _ = primeFactorMultinomialCount n := bridge n
    _ = (Ω n)! /
        n.factorization.prod (fun _ multiplicity => multiplicity!) :=
      primeFactorMultinomialCount_formula n

/-- The three equivalent spaces have the same exact multinomial cardinality
under the sole enumeration bridge. -/
theorem MULTINOMIAL_PATH_CARDINALITY_TRIPLE
    (bridge : MultinomialEnumerationBridge)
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
  ⟨orderedPrimeFactorization_card_eq_multinomial bridge n,
    peelPath_card_eq_multinomial bridge n,
    wellFoundedPeelPath_card_eq_multinomial bridge n⟩

/-- Universal general count statement, phrased on the explicit finite count so
it carries no hidden typeclass argument. -/
def UniversalMultinomialPermutationCountTheory : Prop :=
  ∀ n : ℕ,
    primeFactorPermutationCount n =
      (Ω n)! /
        n.factorization.prod (fun _ multiplicity => multiplicity!)

/-- Conditional zero-input closure of the universal multinomial count. -/
theorem MONSTER_THEOREM_MULTINOMIAL_COUNT_FROM_BRIDGE
    (bridge : MultinomialEnumerationBridge) :
    UniversalMultinomialPermutationCountTheory :=
  MULTINOMIAL_ENUMERATION_BRIDGE_IFF_EXPLICIT.mp bridge

/-- Conditional capstone.  It records the already unconditional squarefree and
prime-power sectors together with the one general enumeration bridge and its
universal consequence. -/
structure MonsterMultinomialConditionalPackage : Prop where
  extremalCountTerminal : MonsterExtremalCountTerminalPackage
  enumerationBridge : MultinomialEnumerationBridge
  universalMultinomialCount : UniversalMultinomialPermutationCountTheory

/-- Assemble the conditional multinomial capstone from exactly the named
bridge. -/
theorem MONSTER_THEOREM_MULTINOMIAL_CONDITIONAL_ROOT
    (bridge : MultinomialEnumerationBridge) :
    MonsterMultinomialConditionalPackage where
  extremalCountTerminal := MONSTER_THEOREM_EXTREMAL_COUNT_TERMINAL_ROOT
  enumerationBridge := bridge
  universalMultinomialCount :=
    MONSTER_THEOREM_MULTINOMIAL_COUNT_FROM_BRIDGE bridge

end Monster
end FactorExtrema
