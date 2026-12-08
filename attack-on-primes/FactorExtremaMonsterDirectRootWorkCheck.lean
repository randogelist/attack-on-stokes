import FactorExtremaMonsterConcrete

/-!
# Isolated work check for the direct factor-extrema Monster root

This target checks the direct theorem route separately from the generic
five-gate receiver.  It forces elaboration of the six concrete package fields,
the named certificate, the direct root, the public root, and the independent
receiver cross-check.

There are no dummy gates in this module.  Native success is a scoped work pass,
not final certification or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace Monster
namespace DirectRootWorkCheck

example {n : ℕ} (hn : 1 < n) : ConcreteMonsterPackage n :=
  MONSTER_THEOREM_DIRECT hn

example {n : ℕ} (hn : 1 < n) : ConcreteMonsterCertificate n :=
  MONSTER_THEOREM_CERTIFICATE hn

example {n : ℕ} (hn : 1 < n) : ConcreteMonsterPackage n :=
  MONSTER_THEOREM hn

example {n : ℕ} (hn : 1 < n) : ConcreteMonsterPackage n :=
  MONSTER_THEOREM_FROM_CONCRETE_RECEIVER hn

example {n : ℕ} (hn : 1 < n) :
    LeastPrimePeelStatement n ∧ GreatestPrimePeelStatement n := by
  have h := MONSTER_THEOREM_CERTIFICATE hn
  exact ⟨h.leastPrimePeel, h.greatestPrimePeel⟩

example {n : ℕ} (hn : 1 < n) :
    MultiplicativeBVDescentStatement n ∧
      ArithmeticGeometrySpectralStatement n ∧
      ExplicitCollapseStatement n := by
  have h := MONSTER_THEOREM_CERTIFICATE hn
  exact ⟨h.multiplicativeBVDescent,
    h.arithmeticGeometrySpectral,
    h.explicitCollapse⟩

end DirectRootWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.ConcreteMonsterPackage
#check @FactorExtrema.Monster.ConcreteMonsterCertificate
#check @FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE_RECEIVER
#check @FactorExtrema.Monster.MONSTER_THEOREM_FROM_CONCRETE_RECEIVER
#check @FactorExtrema.Monster.MONSTER_THEOREM_DIRECT
#check @FactorExtrema.Monster.MONSTER_THEOREM_CERTIFICATE
#check @FactorExtrema.Monster.MONSTER_THEOREM
#check @FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE

#print axioms FactorExtrema.Monster.LEAST_PRIME_PEEL_GATE_PROOF
#print axioms FactorExtrema.Monster.GREATEST_PRIME_PEEL_GATE_PROOF
#print axioms FactorExtrema.Monster.MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
#print axioms FactorExtrema.Monster.ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
#print axioms FactorExtrema.Monster.EXPLICIT_COLLAPSE_GATE_PROOF
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_FROM_CONCRETE_RECEIVER
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_DIRECT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_CERTIFICATE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE
