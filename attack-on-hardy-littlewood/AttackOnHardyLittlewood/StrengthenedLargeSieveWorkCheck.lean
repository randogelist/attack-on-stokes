/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedLargeSievePrebuild

/-!
# Native work check for the affine large-sieve Hardy--Littlewood frontier

The capstone checks the one-pair, finite-family, and two-family paths while
keeping the affine large-sieve estimates and decay margin explicit.
-/

namespace AttackOnHardyLittlewood

/-- Single capstone for the affine large-sieve B-Tier frontier. -/
theorem HARDY_LITTLEWOOD_LARGE_SIEVE_FRONTIER_B_TIER_READY :
    strengthenedPrebuildStatements.primePairHardyLittlewood
        strengthenedPrebuildPair ∧
      strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
        strengthenedPrebuildRegistry ∧
      strengthenedPrebuildStatements.twoFamilyDensityRatio
        strengthenedPrebuildPair strengthenedPrebuildPair := by
  constructor
  · exact STRENGTHENED_LARGE_SIEVE_PREBUILD_ONE_PAIR
  constructor
  · exact STRENGTHENED_LARGE_SIEVE_PREBUILD_FINITE_FAMILY
  · exact STRENGTHENED_LARGE_SIEVE_PREBUILD_TWO_FAMILY

#print axioms AttackOnHardyLittlewood.HARDY_LITTLEWOOD_LARGE_SIEVE_FRONTIER_B_TIER_READY

end AttackOnHardyLittlewood
