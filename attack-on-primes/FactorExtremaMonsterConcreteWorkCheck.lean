import FactorExtremaMonsterConcrete

/-!
# Work check for the concrete factor-extrema Monster theorem

This target forces elaboration of all five concrete gate propositions, their
unconditional proofs, the concrete typeclass instances, the specialized
receiver, and the flattened theorem package.

There are no dummy gate instances in this module.  Native success remains a
work pass, not final certification or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace ConcreteWorkCheck

example {n : ℕ} (hn : 1 < n) :
    n.minFac = maxPrimeFactor n ↔ IsPrimePow n := by
  have h :=
    (MONSTER_THEOREM_CONCRETE_RECEIVER hn).spine.explicitCollapseProof hn
  exact h.1

example {n : ℕ} (hn : 1 < n) (hcomp : ¬n.Prime) :
    n.minFac * maxPrimeFactor n = n ↔ Ω n = 2 := by
  have h :=
    (MONSTER_THEOREM_CONCRETE_RECEIVER hn).spine.explicitCollapseProof hn
  exact h.2.2 hcomp

example {n : ℕ} (hn : 1 < n) :
    Ω (maxProperFactor n) = Ω n - 1 := by
  have h :=
    (MONSTER_THEOREM_CONCRETE_RECEIVER hn).spine.leastPrimePeelProof hn
  exact h.2.2.2.2

example {n : ℕ} (hn : 1 < n) :
    Ω (leastPrimeCoatom n) = Ω n - 1 := by
  have h :=
    (MONSTER_THEOREM_CONCRETE_RECEIVER hn).spine.greatestPrimePeelProof hn
  exact h.2.2.2.2

end ConcreteWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.LeastPrimePeelStatement
#check @FactorExtrema.Monster.GreatestPrimePeelStatement
#check @FactorExtrema.Monster.MultiplicativeBVDescentStatement
#check @FactorExtrema.Monster.ArithmeticGeometrySpectralStatement
#check @FactorExtrema.Monster.ExplicitCollapseStatement
#check @FactorExtrema.Monster.LEAST_PRIME_PEEL_GATE_PROOF
#check @FactorExtrema.Monster.GREATEST_PRIME_PEEL_GATE_PROOF
#check @FactorExtrema.Monster.MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
#check @FactorExtrema.Monster.ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
#check @FactorExtrema.Monster.EXPLICIT_COLLAPSE_GATE_PROOF
#check @FactorExtrema.Monster.concreteSpecification
#check @FactorExtrema.Monster.ConcreteMonsterPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE_RECEIVER
#check @FactorExtrema.Monster.MONSTER_THEOREM
#check @FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE

#print axioms FactorExtrema.Monster.LEAST_PRIME_PEEL_GATE_PROOF
#print axioms FactorExtrema.Monster.GREATEST_PRIME_PEEL_GATE_PROOF
#print axioms FactorExtrema.Monster.MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
#print axioms FactorExtrema.Monster.ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
#print axioms FactorExtrema.Monster.EXPLICIT_COLLAPSE_GATE_PROOF
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE_RECEIVER
#print axioms FactorExtrema.Monster.MONSTER_THEOREM
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE
