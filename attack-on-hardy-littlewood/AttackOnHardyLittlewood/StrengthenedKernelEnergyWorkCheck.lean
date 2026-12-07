/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedKernelEnergyPrebuild

/-!
# Native work check for the kernel-energy Hardy--Littlewood frontier

The capstone checks the one-pair, finite-family, and two-family paths while
keeping centered off-diagonal energy decay and its exponent margin explicit.
-/

namespace AttackOnHardyLittlewood

/-- Single capstone for the kernel-energy B-Tier frontier. -/
theorem HARDY_LITTLEWOOD_KERNEL_ENERGY_FRONTIER_B_TIER_READY :
    strengthenedPrebuildStatements.primePairHardyLittlewood
        strengthenedPrebuildPair ∧
      strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
        strengthenedPrebuildRegistry ∧
      strengthenedPrebuildStatements.twoFamilyDensityRatio
        strengthenedPrebuildPair strengthenedPrebuildPair := by
  constructor
  · exact STRENGTHENED_KERNEL_ENERGY_PREBUILD_ONE_PAIR
  constructor
  · exact STRENGTHENED_KERNEL_ENERGY_PREBUILD_FINITE_FAMILY
  · exact STRENGTHENED_KERNEL_ENERGY_PREBUILD_TWO_FAMILY

#print axioms AttackOnHardyLittlewood.HARDY_LITTLEWOOD_KERNEL_ENERGY_FRONTIER_B_TIER_READY

end AttackOnHardyLittlewood
