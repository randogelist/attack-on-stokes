/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedDyadicPrebuild

/-!
# Native work check for the dyadic Hardy--Littlewood frontier

The capstone checks the one-pair, finite-family, and two-family receivers while
keeping graph transport, every denominator block, and summability distinct in
the source contract.
-/

namespace AttackOnHardyLittlewood

/-- Single capstone for the decomposed dyadic B-Tier frontier. -/
theorem HARDY_LITTLEWOOD_DYADIC_FRONTIER_B_TIER_READY :
    strengthenedPrebuildStatements.primePairHardyLittlewood
        strengthenedPrebuildPair ∧
      strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
        strengthenedPrebuildRegistry ∧
      strengthenedPrebuildStatements.twoFamilyDensityRatio
        strengthenedPrebuildPair strengthenedPrebuildPair := by
  constructor
  · exact STRENGTHENED_DYADIC_PREBUILD_ONE_PAIR
  constructor
  · exact STRENGTHENED_DYADIC_PREBUILD_FINITE_FAMILY
  · exact STRENGTHENED_DYADIC_PREBUILD_TWO_FAMILY

#print axioms AttackOnHardyLittlewood.HARDY_LITTLEWOOD_DYADIC_FRONTIER_B_TIER_READY

end AttackOnHardyLittlewood
