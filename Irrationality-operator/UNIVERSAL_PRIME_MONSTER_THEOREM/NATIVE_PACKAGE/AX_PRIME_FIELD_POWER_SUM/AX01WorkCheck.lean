import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_PRIME_FIELD_POWER_SUM.SUB_PACKAGE_MAIN
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_PRIME_FIELD_POWER_SUM.supplication_03.NativeProvider_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

example (q : ℕ) [Fact q.Prime] : PowerSumCancellation q :=
  ax01_native q

example (q : ℕ) [Fact q.Prime] (k : ℕ) (hk : k < q - 1) :
    (∑ x : ZMod q, x ^ k) = 0 :=
  prime_field_power_sum_zero q k hk

example (q : ℕ) [Fact q.Prime] : PowerSumCancellation q :=
  powerSumCancellation_native_candidate q

#check ax01_native
#print axioms ax01_native
#check prime_field_power_sum_zero
#print axioms prime_field_power_sum_zero
#check powerSumCancellation_native_candidate
#print axioms powerSumCancellation_native_candidate

end UniversalPrimeMonsterTheorem
