import LanglandsAssembly.GrandRHArithmeticSkeleton

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.GrandRHArithmeticSkeleton

-- Type checks for the exact conditional receiving roots; no premise is supplied here.
example (A : AutomorphicData) (E : ForwardConditions A) :
    FiniteArithmeticBound A → GRAND_RH A :=
  GRAND_RH_CONDITIONAL_FORMAL_CLOSURE A E

example (A : AutomorphicData) (E : EquivalenceConditions A) :
    GRAND_RH A ↔ FiniteArithmeticBound A :=
  GRAND_RH_iff_finiteArithmeticBound A E

example (A : AutomorphicData) (U : AutomorphicUniverse)
    (C : ExactAutomorphicCoverage A U) (E : ForwardConditions A) :
    FiniteArithmeticBound A → GRAND_RH_on U :=
  GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL A U C E

#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.GRAND_RH_iff_rightZeroFree
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.subexponential_transfer
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.boundedDifference_of_exponentialTail
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.GRAND_RH_CONDITIONAL_FORMAL_CLOSURE
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.GRAND_RH_iff_finiteArithmeticBound
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.offCriticalZero_obstructs_finiteArithmeticBound
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.GRAND_RH_ARITHMETIC_ATLAS
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL

end LanglandsAssembly.GrandRHArithmeticSkeleton
