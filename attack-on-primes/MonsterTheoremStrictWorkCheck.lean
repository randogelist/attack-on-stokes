import MonsterTheoremStrict

/-!
# Work check for the strict concrete MONSTER_THEOREM capstone

This target forces elaboration of the exact seed-cardinality, polynomial,
circuit, sharpness, and bundled capstone declarations.  It contains no dummy
instances and does not import the generic `FactorExtrema.Monster` receiver.

A native pass remains work evidence only and does not itself establish final
certification, database admission, binary publication, or A-Tier promotion.
-/

set_option autoImplicit false

#check @MonsterTheorem.Strict.SeedCardinalityStatement
#check @MonsterTheorem.Strict.PolynomialLowerBoundStatement
#check @MonsterTheorem.Strict.CircuitLowerBoundStatement
#check @MonsterTheorem.Strict.SharpnessStatement
#check @MonsterTheorem.Strict.seedCardinality_proof
#check @MonsterTheorem.Strict.polynomialLowerBound_proof
#check @MonsterTheorem.Strict.circuitLowerBound_proof
#check @MonsterTheorem.Strict.sharpness_proof
#check @MonsterTheorem.Strict.StrictMonsterPackage
#check @MonsterTheorem.Strict.MONSTER_THEOREM_STRICT_CAPSTONE

#print axioms MonsterTheorem.Strict.seedCardinality_proof
#print axioms MonsterTheorem.Strict.polynomialLowerBound_proof
#print axioms MonsterTheorem.Strict.circuitLowerBound_proof
#print axioms MonsterTheorem.Strict.sharpness_proof
#print axioms MonsterTheorem.Strict.MONSTER_THEOREM_STRICT_CAPSTONE
