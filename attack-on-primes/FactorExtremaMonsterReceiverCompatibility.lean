import FactorExtremaMonsterConcrete
import FactorExtremaMonsterSpine

/-!
# Generic-receiver compatibility for the concrete Monster theorem

The unconditional public theorem lives in `FactorExtremaMonsterConcrete` and
has no dependency on the generic gate receiver. This module separately proves
that the same five concrete statements inhabit the reusable
`MonsterSpecification`/typeclass architecture.

This separation keeps receiver compatibility available without placing gate
classes in the public theorem's transitive import path.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster

/-- The exact concrete five-gate specification for the generic receiver. -/
def concreteSpecification (n : ℕ) : MonsterSpecification n where
  leastPrimePeelStatement := LeastPrimePeelStatement n
  greatestPrimePeelStatement := GreatestPrimePeelStatement n
  multiplicativeBVDescentStatement := MultiplicativeBVDescentStatement n
  arithmeticGeometrySpectralStatement := ArithmeticGeometrySpectralStatement n
  explicitCollapseStatement := ExplicitCollapseStatement n

instance concreteLeastPrimePeelGate (n : ℕ) :
    LeastPrimePeelGate (concreteSpecification n) where
  proof := LEAST_PRIME_PEEL_GATE_PROOF n

instance concreteGreatestPrimePeelGate (n : ℕ) :
    GreatestPrimePeelGate (concreteSpecification n) where
  proof := GREATEST_PRIME_PEEL_GATE_PROOF n

instance concreteMultiplicativeBVDescentGate (n : ℕ) :
    MultiplicativeBVDescentGate (concreteSpecification n) where
  proof := MULTIPLICATIVE_BV_DESCENT_GATE_PROOF n

instance concreteArithmeticGeometrySpectralGate (n : ℕ) :
    ArithmeticGeometrySpectralGate (concreteSpecification n) where
  proof := ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF n

instance concreteExplicitCollapseGate (n : ℕ) :
    ExplicitCollapseGate (concreteSpecification n) where
  proof := EXPLICIT_COLLAPSE_GATE_PROOF n

/-- The generic receiver specialized to the exact concrete contract. -/
theorem MONSTER_THEOREM_CONCRETE_RECEIVER {n : ℕ} (hn : 1 < n) :
    MonsterConclusion (concreteSpecification n) :=
  MONSTER_THEOREM_FROM_GATES hn (concreteSpecification n)

/-- Flatten the concrete receiver into the same conjunction returned by the
direct public theorem. -/
theorem MONSTER_THEOREM_FROM_CONCRETE_RECEIVER {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n := by
  have h := MONSTER_THEOREM_CONCRETE_RECEIVER hn
  exact ⟨h.structural,
    h.spine.leastPrimePeelProof,
    h.spine.greatestPrimePeelProof,
    h.spine.multiplicativeBVDescentProof,
    h.spine.arithmeticGeometrySpectralProof,
    h.spine.explicitCollapseProof⟩

/-- Proof-irrelevant agreement of the isolated receiver route and direct route. -/
theorem MONSTER_THEOREM_RECEIVER_EQ_DIRECT {n : ℕ} (hn : 1 < n) :
    MONSTER_THEOREM_FROM_CONCRETE_RECEIVER hn = MONSTER_THEOREM_DIRECT hn :=
  Subsingleton.elim _ _

end Monster
end FactorExtrema
