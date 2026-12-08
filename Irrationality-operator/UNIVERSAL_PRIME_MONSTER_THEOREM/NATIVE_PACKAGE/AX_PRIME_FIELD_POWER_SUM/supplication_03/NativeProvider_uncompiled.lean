import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_PRIME_FIELD_POWER_SUM.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

namespace UniversalPrimeMonsterTheorem

/-- Compatibility declaration for the existing verified-root import path.
Use ax01_native in new assembly code. The type is unchanged. -/
theorem powerSumCancellation_native_candidate
    (q : ℕ) [Fact q.Prime] : PowerSumCancellation q :=
  ax01_native q

end UniversalPrimeMonsterTheorem
