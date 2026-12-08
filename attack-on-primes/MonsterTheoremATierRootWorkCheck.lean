import MonsterTheoremATierRoot

/-!
# Work check for the final concrete MONSTER_THEOREM A-Tier root

This target forces elaboration of the exact source- and target-fibre counts,
polynomial optimality, expression-circuit depth optimality, shared
straight-line multiplication-count optimality, and the final bundled root.

It contains no dummy instances and does not import the generic
`FactorExtrema.Monster` conditional receiver.  A native pass remains work
evidence only and does not itself establish final certification, database
admission, binary publication, or A-Tier promotion.
-/

set_option autoImplicit false

#check @MonsterTheorem.ATier.SourceSeedCardinalityStatement
#check @MonsterTheorem.ATier.TargetSeedCardinalityStatement
#check @MonsterTheorem.ATier.PolynomialOptimalityStatement
#check @MonsterTheorem.ATier.ExpressionDepthOptimalityStatement
#check @MonsterTheorem.ATier.StraightLineOptimalityStatement
#check @MonsterTheorem.ATier.MonsterATierPackage
#check @MonsterTheorem.ATier.sourceSeedCardinality_proof
#check @MonsterTheorem.ATier.targetSeedCardinality_proof
#check @MonsterTheorem.ATier.polynomialOptimality_proof
#check @MonsterTheorem.ATier.expressionDepthOptimality_proof
#check @MonsterTheorem.ATier.straightLineOptimality_proof
#check @MonsterTheorem.ATier.MONSTER_THEOREM_A_TIER_ROOT

#print axioms MonsterTheorem.ATier.sourceSeedCardinality_proof
#print axioms MonsterTheorem.ATier.targetSeedCardinality_proof
#print axioms MonsterTheorem.ATier.polynomialOptimality_proof
#print axioms MonsterTheorem.ATier.expressionDepthOptimality_proof
#print axioms MonsterTheorem.ATier.straightLineOptimality_proof
#print axioms MonsterTheorem.ATier.MONSTER_THEOREM_A_TIER_ROOT
