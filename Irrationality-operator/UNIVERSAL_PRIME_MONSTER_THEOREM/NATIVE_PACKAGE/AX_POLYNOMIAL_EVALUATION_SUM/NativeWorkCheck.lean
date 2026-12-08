import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_POLYNOMIAL_EVALUATION_SUM.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

example (q : ℕ) [Fact q.Prime] : PolynomialCancellation q :=
  ax02_native q

example (q : ℕ) [Fact q.Prime] (G : (ZMod q)[X])
    (hG : G.natDegree < q - 1) :
    (∑ x : ZMod q, G.eval x) = 0 :=
  polynomial_eval_sum_zero_of_natDegree_lt_native q G hG

#check polynomial_eval_sum_zero_of_natDegree_lt
#check polynomialCancellation_native
#print axioms polynomialCancellation_native
#check ax02_native
#print axioms ax02_native
#check polynomial_eval_sum_zero_of_natDegree_lt_native
#print axioms polynomial_eval_sum_zero_of_natDegree_lt_native

end UniversalPrimeMonsterTheorem
