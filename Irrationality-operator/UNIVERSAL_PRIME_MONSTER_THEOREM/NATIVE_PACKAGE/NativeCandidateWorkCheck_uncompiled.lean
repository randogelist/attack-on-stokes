import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.NativeCandidate_uncompiled

set_option autoImplicit false
noncomputable section

namespace UniversalPrimeMonsterTheorem

-- Force arbitrary-prime application of the exact unconditional candidate.
example (q : ℕ) [Fact q.Prime] : MonsterPackage q :=
  UNIVERSAL_PRIME_MONSTER_THEOREM_native_candidate q

-- Separately consume each conclusion, so the intended interfaces remain visible.
example (q : ℕ) [Fact q.Prime] : PolynomialBound q :=
  (UNIVERSAL_PRIME_MONSTER_THEOREM_native_candidate q).polynomial_bound

example (q : ℕ) [Fact q.Prime] : ExpressionBound q :=
  (UNIVERSAL_PRIME_MONSTER_THEOREM_native_candidate q).expression_bound

example (q : ℕ) [Fact q.Prime] : StraightLineBound q :=
  (UNIVERSAL_PRIME_MONSTER_THEOREM_native_candidate q).straight_line_bound

example (q : ℕ) [Fact q.Prime] : DivisorDegreeSharp q :=
  (UNIVERSAL_PRIME_MONSTER_THEOREM_native_candidate q).divisor_degree_sharp

example (q : ℕ) [Fact q.Prime] : DivisorDepthSharp q :=
  (UNIVERSAL_PRIME_MONSTER_THEOREM_native_candidate q).divisor_depth_sharp

#check powerSumCancellation_native_candidate
#print axioms powerSumCancellation_native_candidate
#check fibreIndicatorWitness_native_candidate
#print axioms fibreIndicatorWitness_native_candidate
#check powerImageWitness_native_candidate
#print axioms powerImageWitness_native_candidate
#check balancedPowerWitness_native_candidate
#print axioms balancedPowerWitness_native_candidate
#check UNIVERSAL_PRIME_MONSTER_THEOREM_native_candidate
#print axioms UNIVERSAL_PRIME_MONSTER_THEOREM_native_candidate

end UniversalPrimeMonsterTheorem
