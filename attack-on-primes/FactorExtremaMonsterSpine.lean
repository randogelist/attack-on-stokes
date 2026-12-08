import FactorExtremaStructural

/-!
# Factor-extrema Monster theorem conditional spine

This module provides the formal receiver architecture for the factor-extrema
`MONSTER_THEOREM` target.

A concrete `MonsterSpecification n` names exactly five mathematical gate
statements. The module then separates three layers:

1. one class for each gate proof;
2. `MonsterSpine`, the explicit five-proof packet;
3. `MonsterConclusion`, which combines the existing structural
   factor-extrema package with the supplied spine.

No concrete Monster specification and no gate inhabitant is constructed here.
Consequently this is a conditional formal closure only. The public name
`MONSTER_THEOREM` is deliberately reserved for the concrete specialization in
`FactorExtremaMonsterConcrete`; the generic receiver is named
`MONSTER_THEOREM_FROM_GATES`.
-/

set_option autoImplicit false

namespace FactorExtrema
namespace Monster

/-- The exact five-proposition contract consumed by the Monster closure.

There is deliberately no free assembly map and no separate target-equivalent
premise. The terminal readout is the statement carried by
`explicitCollapseStatement`; a concrete future specification must state it
explicitly. -/
structure MonsterSpecification (n : ℕ) where
  leastPrimePeelStatement : Prop
  greatestPrimePeelStatement : Prop
  multiplicativeBVDescentStatement : Prop
  arithmeticGeometrySpectralStatement : Prop
  explicitCollapseStatement : Prop

/-- Supplied proof of the least-prime peeling obligation. -/
class LeastPrimePeelGate {n : ℕ}
    (spec : MonsterSpecification n) : Prop where
  proof : spec.leastPrimePeelStatement

/-- Supplied proof of the greatest-prime peeling obligation. -/
class GreatestPrimePeelGate {n : ℕ}
    (spec : MonsterSpecification n) : Prop where
  proof : spec.greatestPrimePeelStatement

/-- Supplied proof of the multiplicative bounded-variation descent. -/
class MultiplicativeBVDescentGate {n : ℕ}
    (spec : MonsterSpecification n) : Prop where
  proof : spec.multiplicativeBVDescentStatement

/-- Supplied proof of the arithmetic-geometry spectral bridge. -/
class ArithmeticGeometrySpectralGate {n : ℕ}
    (spec : MonsterSpecification n) : Prop where
  proof : spec.arithmeticGeometrySpectralStatement

/-- Supplied proof of the terminal explicit collapse/readout. -/
class ExplicitCollapseGate {n : ℕ}
    (spec : MonsterSpecification n) : Prop where
  proof : spec.explicitCollapseStatement

/-- The exact five-gate packet required by the conditional closure. -/
structure MonsterSpine {n : ℕ} (spec : MonsterSpecification n) : Prop where
  leastPrimePeelProof : spec.leastPrimePeelStatement
  greatestPrimePeelProof : spec.greatestPrimePeelStatement
  multiplicativeBVDescentProof : spec.multiplicativeBVDescentStatement
  arithmeticGeometrySpectralProof : spec.arithmeticGeometrySpectralStatement
  explicitCollapseProof : spec.explicitCollapseStatement

namespace MonsterSpine

/-- Package the five independently supplied class instances into one spine. -/
def ofGates {n : ℕ} (spec : MonsterSpecification n)
    [LeastPrimePeelGate spec]
    [GreatestPrimePeelGate spec]
    [MultiplicativeBVDescentGate spec]
    [ArithmeticGeometrySpectralGate spec]
    [ExplicitCollapseGate spec] :
    MonsterSpine spec where
  leastPrimePeelProof :=
    (inferInstance : LeastPrimePeelGate spec).proof
  greatestPrimePeelProof :=
    (inferInstance : GreatestPrimePeelGate spec).proof
  multiplicativeBVDescentProof :=
    (inferInstance : MultiplicativeBVDescentGate spec).proof
  arithmeticGeometrySpectralProof :=
    (inferInstance : ArithmeticGeometrySpectralGate spec).proof
  explicitCollapseProof :=
    (inferInstance : ExplicitCollapseGate spec).proof

end MonsterSpine

/-- The conditional Monster result: established structural factor-extrema
geometry together with the exact five-gate packet. -/
structure MonsterConclusion {n : ℕ}
    (spec : MonsterSpecification n) : Prop where
  structural : StructuralFactorPackage n
  spine : MonsterSpine spec

/-- Close the Monster receiver from an explicit spine. -/
theorem monsterConclusionOfSpine {n : ℕ} (hn : 1 < n)
    (spec : MonsterSpecification n) (spine : MonsterSpine spec) :
    MonsterConclusion spec where
  structural := STRUCTURAL_FACTOR_EXTREMA hn
  spine := spine

/-- Named conditional formal closure from the explicit five-gate spine. -/
theorem MONSTER_THEOREM_CONDITIONAL_FORMAL_CLOSURE {n : ℕ}
    (hn : 1 < n) (spec : MonsterSpecification n)
    (spine : MonsterSpine spec) : MonsterConclusion spec :=
  monsterConclusionOfSpine hn spec spine

/-- For a fixed concrete specification and nontrivial integer, the conditional
Monster conclusion is equivalent to supplying the complete five-gate spine. -/
theorem MONSTER_CONCLUSION_IFF_SPINE {n : ℕ} (hn : 1 < n)
    (spec : MonsterSpecification n) :
    MonsterConclusion spec ↔ MonsterSpine spec := by
  constructor
  · intro h
    exact h.spine
  · intro h
    exact monsterConclusionOfSpine hn spec h

/-- Typeclass-facing generic receiver.

This declaration performs no gate construction. It only packages five supplied
instances together with the existing structural factor-extrema package. -/
theorem MONSTER_THEOREM_FROM_GATES {n : ℕ} (hn : 1 < n)
    (spec : MonsterSpecification n)
    [LeastPrimePeelGate spec]
    [GreatestPrimePeelGate spec]
    [MultiplicativeBVDescentGate spec]
    [ArithmeticGeometrySpectralGate spec]
    [ExplicitCollapseGate spec] :
    MonsterConclusion spec :=
  MONSTER_THEOREM_CONDITIONAL_FORMAL_CLOSURE hn spec
    (MonsterSpine.ofGates spec)

end Monster
end FactorExtrema
