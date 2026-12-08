import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_PRIME_FIELD_POWER_SUM.SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace UniversalPrimeMonsterTheorem

/-- Prepared direct discharge of AX01 using the existing pinned finite-field
power-sum theorem. No native work result is claimed. -/
theorem powerSumCancellation_native_candidate
    (q : ℕ) [Fact q.Prime] : PowerSumCancellation q := by
  intro k hk
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod q) k
    (by simpa only [ZMod.card] using hk)

end UniversalPrimeMonsterTheorem
