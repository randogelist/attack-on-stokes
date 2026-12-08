import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_UNIVERSAL_COMPRESSION_BOUND.supplication_01.Proof
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_PRIME_FIELD_POWER_SUM.supplication_03.NativeProvider_uncompiled
import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_FIBRE_INDICATOR.supplication_03.NativeProvider_uncompiled

set_option autoImplicit false
noncomputable section

open Polynomial

namespace UniversalPrimeMonsterTheorem

/-- AX04 native assembly. All cancellation and indicator obligations are
supplied by the upstream proofs. This module imports no AX05–AX07 or final
Monster root. Its new declaration awaits a dedicated native work check. -/
theorem UNIVERSAL_PRIME_POLYNOMIAL_COMPRESSION_native
    (q : ℕ) [Fact q.Prime] : PolynomialBound q := by
  have h01 := powerSumCancellation_native_candidate q
  have h02 := polynomial_eval_sum_zero_of_natDegree_lt q h01
  have h03 := fibreIndicatorWitness_native_candidate q
  exact UNIVERSAL_PRIME_POLYNOMIAL_COMPRESSION q h02 h03

end UniversalPrimeMonsterTheorem
