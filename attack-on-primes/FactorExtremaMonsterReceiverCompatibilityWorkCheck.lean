import FactorExtremaMonsterReceiverCompatibility

/-!
# Isolated work check for Monster receiver compatibility

This target verifies that the unconditional direct gate proofs inhabit the
reusable `MonsterSpecification`/typeclass receiver and that flattening the
receiver reproduces the same concrete theorem proposition.

The public theorem itself is checked elsewhere without importing this layer.
Native success remains a work pass, not final certification or A-Tier
promotion.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster
namespace ReceiverCompatibilityWorkCheck

example {n : ℕ} (hn : 1 < n) :
    MonsterConclusion (concreteSpecification n) :=
  MONSTER_THEOREM_CONCRETE_RECEIVER hn

example {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n :=
  MONSTER_THEOREM_FROM_CONCRETE_RECEIVER hn

example {n : ℕ} (hn : 1 < n) :
    MONSTER_THEOREM_FROM_CONCRETE_RECEIVER hn = MONSTER_THEOREM_DIRECT hn :=
  MONSTER_THEOREM_RECEIVER_EQ_DIRECT hn

end ReceiverCompatibilityWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.concreteSpecification
#check @FactorExtrema.Monster.concreteLeastPrimePeelGate
#check @FactorExtrema.Monster.concreteGreatestPrimePeelGate
#check @FactorExtrema.Monster.concreteMultiplicativeBVDescentGate
#check @FactorExtrema.Monster.concreteArithmeticGeometrySpectralGate
#check @FactorExtrema.Monster.concreteExplicitCollapseGate
#check @FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE_RECEIVER
#check @FactorExtrema.Monster.MONSTER_THEOREM_FROM_CONCRETE_RECEIVER
#check @FactorExtrema.Monster.MONSTER_THEOREM_RECEIVER_EQ_DIRECT

#print axioms FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE_RECEIVER
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_FROM_CONCRETE_RECEIVER
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_RECEIVER_EQ_DIRECT
