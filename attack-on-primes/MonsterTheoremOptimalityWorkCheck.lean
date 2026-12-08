import MonsterTheoremOptimality

/-!
# Work check for exact MONSTER_THEOREM optimality

This target forces elaboration of the concrete polynomial-converter object,
the canonical exact-degree witness, the polynomial optimality theorem, and the
final promotion root combining polynomial and arithmetic-circuit sharpness.

It contains no dummy instances and does not import the generic
`FactorExtrema.Monster` conditional receiver.

A native pass remains work evidence only and does not itself establish final
certification, database admission, binary publication, or A-Tier promotion.
-/

set_option autoImplicit false

#check @MonsterTheorem.Optimality.PolynomialConverter
#check @MonsterTheorem.Optimality.polynomialConverter_degree_lower
#check @MonsterTheorem.Optimality.canonicalPolynomialConverter
#check @MonsterTheorem.Optimality.canonicalPolynomialConverter_degree
#check @MonsterTheorem.Optimality.MONSTER_THEOREM_POLYNOMIAL_OPTIMALITY
#check @MonsterTheorem.Optimality.MONSTER_THEOREM_PROMOTION_ROOT

#print axioms MonsterTheorem.Optimality.polynomialConverter_degree_lower
#print axioms MonsterTheorem.Optimality.canonicalPolynomialConverter_degree
#print axioms MonsterTheorem.Optimality.MONSTER_THEOREM_POLYNOMIAL_OPTIMALITY
#print axioms MonsterTheorem.Optimality.MONSTER_THEOREM_PROMOTION_ROOT
