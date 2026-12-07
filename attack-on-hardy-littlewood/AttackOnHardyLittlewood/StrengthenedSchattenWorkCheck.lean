/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedSchattenPrebuild

/-!
# Native work check for the quantitative Schatten frontier

The capstone checks the one-pair, finite-family, and two-family receivers while
keeping rank, Hilbert--Schmidt, trace-domination, and tail-summability work
obligations distinct in the source contract.
-/

namespace AttackOnHardyLittlewood

/-- Single capstone for the lower-level Schatten B-Tier frontier. -/
theorem HARDY_LITTLEWOOD_SCHATTEN_FRONTIER_B_TIER_READY :
    strengthenedPrebuildStatements.primePairHardyLittlewood
        strengthenedPrebuildPair ∧
      strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
        strengthenedPrebuildRegistry ∧
      strengthenedPrebuildStatements.twoFamilyDensityRatio
        strengthenedPrebuildPair strengthenedPrebuildPair := by
  constructor
  · exact STRENGTHENED_SCHATTEN_PREBUILD_ONE_PAIR
  constructor
  · exact STRENGTHENED_SCHATTEN_PREBUILD_FINITE_FAMILY
  · exact STRENGTHENED_SCHATTEN_PREBUILD_TWO_FAMILY

#print axioms AttackOnHardyLittlewood.HARDY_LITTLEWOOD_SCHATTEN_FRONTIER_B_TIER_READY

end AttackOnHardyLittlewood
