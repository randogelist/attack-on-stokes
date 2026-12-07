/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedBilinearOperatorPrebuild

/-!
# Native work check for the normalized bilinear-operator frontier

The capstone checks the one-pair, finite-family, and two-family paths while
keeping the normalized block operator decay and its margin explicit.
-/

namespace AttackOnHardyLittlewood

/-- Single capstone for the normalized bilinear-operator B-Tier frontier. -/
theorem HARDY_LITTLEWOOD_BILINEAR_OPERATOR_FRONTIER_B_TIER_READY :
    strengthenedPrebuildStatements.primePairHardyLittlewood
        strengthenedPrebuildPair ∧
      strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
        strengthenedPrebuildRegistry ∧
      strengthenedPrebuildStatements.twoFamilyDensityRatio
        strengthenedPrebuildPair strengthenedPrebuildPair := by
  constructor
  · exact STRENGTHENED_BILINEAR_OPERATOR_PREBUILD_ONE_PAIR
  constructor
  · exact STRENGTHENED_BILINEAR_OPERATOR_PREBUILD_FINITE_FAMILY
  · exact STRENGTHENED_BILINEAR_OPERATOR_PREBUILD_TWO_FAMILY

#print axioms AttackOnHardyLittlewood.HARDY_LITTLEWOOD_BILINEAR_OPERATOR_FRONTIER_B_TIER_READY

end AttackOnHardyLittlewood
