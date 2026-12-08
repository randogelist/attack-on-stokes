import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_POLYNOMIAL_EVALUATION_SUM.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem
namespace AX01Handoff

/-- Verify that the AX02 public facade consumes the unconditional AX01
supplier. This test is intentionally not imported by the AX01 production
facade, so it introduces no reverse production dependency or import cycle. -/
theorem ax01_supplies_ax02 (q : ℕ) [Fact q.Prime] :
    PolynomialCancellation q :=
  polynomial_eval_sum_zero_of_natDegree_lt q (ax01_native q)

/-- Check the expanded polynomial evaluation cancellation interface. -/
example (q : ℕ) [Fact q.Prime] (G : (ZMod q)[X])
    (hG : G.natDegree < q - 1) : evalSum q G = 0 :=
  ax01_supplies_ax02 q G hG

#check ax01_supplies_ax02
#print axioms ax01_supplies_ax02

end AX01Handoff
end UniversalPrimeMonsterTheorem
