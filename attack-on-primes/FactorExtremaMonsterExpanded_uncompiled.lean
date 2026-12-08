import FactorExtremaMonsterTerminal

/-!
# Expanded receiver-free factor-extrema Monster root

The public theorem `FactorExtrema.Monster.MONSTER_THEOREM` already proves the
six-component concrete package directly.  This module removes the remaining
presentation indirection by spelling out the five gate statements inside one
proposition.  The expanded proposition is definitionally equivalent to
`ConcreteMonsterPackage` and therefore adds no premise and changes no
mathematical content.

The filename is deliberately marked `_uncompiled`.  This source has been
prepared and statically inspected only; it is not a native work pass, final
certification, database admission, published binary, or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- Fully expanded receiver-free theorem surface.  Unlike the generic receiver,
this proposition contains no specification parameter, gate typeclass, assembly
map, or theorem-equivalent premise. -/
def ExpandedMonsterPackage (n : ℕ) : Prop :=
  StructuralFactorPackage n ∧
  (∀ hn : 1 < n,
    n.minFac.Prime ∧
    n.minFac * maxProperFactor n = n ∧
    maxProperFactor n < n ∧
    (maxProperFactor n).factorization =
      n.factorization - Finsupp.single n.minFac 1 ∧
    Ω (maxProperFactor n) = Ω n - 1 ∧
    ∃ path : PeelPath n,
      path.factors = Stripping.ascendingFactors n) ∧
  (∀ hn : 1 < n,
    (maxPrimeFactor n).Prime ∧
    maxPrimeFactor n * leastPrimeCoatom n = n ∧
    leastPrimeCoatom n < n ∧
    (leastPrimeCoatom n).factorization =
      n.factorization - Finsupp.single (maxPrimeFactor n) 1 ∧
    Ω (leastPrimeCoatom n) = Ω n - 1 ∧
    ∃ path : PeelPath n,
      path.factors = Stripping.descendingFactors n) ∧
  (PrimeSupport.TropicalPrimeSupportLaws ∧
    CoatomLaws.TropicalCoatomLaws ∧
    ∀ hn : 1 < n,
      Nonempty (WellFoundedMultiplicativeBVDescentWitness n)) ∧
  (∀ hn : 0 < n,
    ArithmeticGeometrySpectralBridge n) ∧
  (∀ hn : 1 < n,
    let coordinates := collapseCoordinates n
    (coordinates.leastPrime = coordinates.greatestPrime ↔ IsPrimePow n) ∧
    (PrimeSupport.primeSupportWidth n = 0 ↔ IsPrimePow n) ∧
    (¬n.Prime →
      (coordinates.leastPrime * coordinates.greatestPrime = n ↔
        coordinates.rank = 2)))

/-- The expanded theorem surface and the established concrete package are
exactly the same proposition after unfolding their definitions. -/
theorem EXPANDED_MONSTER_PACKAGE_IFF_CONCRETE (n : ℕ) :
    ExpandedMonsterPackage n ↔ ConcreteMonsterPackage n := by
  rfl

/-- Pointwise expanded Monster theorem for every nontrivial integer. -/
theorem MONSTER_THEOREM_EXPANDED {n : ℕ} (hn : 1 < n) :
    ExpandedMonsterPackage n :=
  (EXPANDED_MONSTER_PACKAGE_IFF_CONCRETE n).mpr
    (MONSTER_THEOREM hn)

/-- Zero-input universal expanded theorem. -/
def UniversalExpandedMonsterTheory : Prop :=
  ∀ n : ℕ, 1 < n → ExpandedMonsterPackage n

/-- Universal expanded root. -/
theorem MONSTER_THEOREM_EXPANDED_UNIVERSAL_ROOT :
    UniversalExpandedMonsterTheory := by
  intro n hn
  exact MONSTER_THEOREM_EXPANDED hn

/-- Expanding the concrete package does not strengthen or weaken the universal
statement. -/
theorem UNIVERSAL_EXPANDED_MONSTER_IFF_CONCRETE :
    UniversalExpandedMonsterTheory ↔ UniversalConcreteMonsterTheory := by
  constructor
  · intro h n hn
    exact (EXPANDED_MONSTER_PACKAGE_IFF_CONCRETE n).mp (h n hn)
  · intro h n hn
    exact (EXPANDED_MONSTER_PACKAGE_IFF_CONCRETE n).mpr (h n hn)

/-- Receiver-free capstone combining the fully expanded universal theorem with
the existing canonical and exact-canonical terminal root. -/
structure MonsterExpandedTerminalPackage : Prop where
  expanded : UniversalExpandedMonsterTheory
  terminal : MonsterTerminalPackage
  expandedIffConcrete :
    UniversalExpandedMonsterTheory ↔ UniversalConcreteMonsterTheory

/-- Zero-input expanded terminal root. -/
theorem MONSTER_THEOREM_EXPANDED_TERMINAL_ROOT :
    MonsterExpandedTerminalPackage where
  expanded := MONSTER_THEOREM_EXPANDED_UNIVERSAL_ROOT
  terminal := MONSTER_THEOREM_TERMINAL_ROOT
  expandedIffConcrete := UNIVERSAL_EXPANDED_MONSTER_IFF_CONCRETE

end Monster
end FactorExtrema
