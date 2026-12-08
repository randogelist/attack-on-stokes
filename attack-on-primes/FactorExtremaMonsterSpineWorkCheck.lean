import FactorExtremaMonsterSpine

/-!
# Work check for the factor-extrema Monster conditional spine

The `dummySpecification` below is tagged architecture-only.  Every gate and
its final readout are `True`; it checks only that the five typeclass gates feed
the explicit spine and root closure.  It carries no mathematical evidence for
a concrete Monster theorem and must never be promoted as a gate construction.
-/

set_option autoImplicit false

namespace FactorExtrema
namespace Monster
namespace WorkCheck

/-- DUMMY_ARCHITECTURE_ONLY: a harmless wiring specification. -/
def dummySpecification (n : ℕ) : MonsterSpecification n where
  leastPrimePeelStatement := True
  greatestPrimePeelStatement := True
  multiplicativeBVDescentStatement := True
  arithmeticGeometrySpectralStatement := True
  explicitCollapseStatement := True
  finalConclusion := True
  assemble := fun _ _ _ _ _ => True.intro

instance dummyLeastPrimePeelGate (n : ℕ) :
    LeastPrimePeelGate (dummySpecification n) where
  proof := True.intro

instance dummyGreatestPrimePeelGate (n : ℕ) :
    GreatestPrimePeelGate (dummySpecification n) where
  proof := True.intro

instance dummyMultiplicativeBVDescentGate (n : ℕ) :
    MultiplicativeBVDescentGate (dummySpecification n) where
  proof := True.intro

instance dummyArithmeticGeometrySpectralGate (n : ℕ) :
    ArithmeticGeometrySpectralGate (dummySpecification n) where
  proof := True.intro

instance dummyExplicitCollapseGate (n : ℕ) :
    ExplicitCollapseGate (dummySpecification n) where
  proof := True.intro

example {n : ℕ} (hn : 1 < n) :
    MonsterConclusion (dummySpecification n) :=
  MONSTER_THEOREM hn (dummySpecification n)

end WorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.MonsterSpecification
#check @FactorExtrema.Monster.LeastPrimePeelGate
#check @FactorExtrema.Monster.GreatestPrimePeelGate
#check @FactorExtrema.Monster.MultiplicativeBVDescentGate
#check @FactorExtrema.Monster.ArithmeticGeometrySpectralGate
#check @FactorExtrema.Monster.ExplicitCollapseGate
#check @FactorExtrema.Monster.MonsterSpine
#check @FactorExtrema.Monster.MonsterConclusion
#check @FactorExtrema.Monster.MONSTER_THEOREM_CONDITIONAL_FORMAL_CLOSURE
#check @FactorExtrema.Monster.MONSTER_CONCLUSION_IFF_SPINE
#check @FactorExtrema.Monster.MONSTER_THEOREM

#print axioms FactorExtrema.Monster.MONSTER_THEOREM_CONDITIONAL_FORMAL_CLOSURE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM
