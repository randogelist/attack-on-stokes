import UNIVERSAL_PRIME_MONSTER_THEOREM.Target_Theorem
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_PRIME_FIELD_POWER_SUM.supplication_03.NativeProvider_uncompiled
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_FIBRE_INDICATOR.supplication_03.NativeProvider_uncompiled
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_COMPRESSION_SHARPNESS.supplication_01.PowerImage_native_uncompiled
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_COMPRESSION_SHARPNESS.supplication_03.BalancedPower_native_uncompiled

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- Source candidate for later removal of all four explicit mathematical
premises. Not part of the already submitted conditional work-check import
closure. This is not a native pass, unconditional closure or certification. -/
theorem UNIVERSAL_PRIME_MONSTER_THEOREM_native_candidate
    (q : ℕ) [Fact q.Prime] : MonsterPackage q := by
  have h01 := powerSumCancellation_native_candidate q
  have h03 := fibreIndicatorWitness_native_candidate q
  have h02 := polynomial_eval_sum_zero_of_natDegree_lt q h01
  have h04 := UNIVERSAL_PRIME_POLYNOMIAL_COMPRESSION q h02 h03
  exact UNIVERSAL_PRIME_MONSTER_THEOREM_of_subaxioms q h01 h03
    (powerImageWitness_native_candidate q h04)
    (balancedPowerWitness_native_candidate q)

end UniversalPrimeMonsterTheorem
