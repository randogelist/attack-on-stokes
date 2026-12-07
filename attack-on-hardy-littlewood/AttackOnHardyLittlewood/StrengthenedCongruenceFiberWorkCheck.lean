/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedCongruenceFiberPrebuild

/-!
# Native work check for the congruence-fiber frontier

The capstone checks the one-pair, finite-family, and two-family paths while
keeping phase-to-affine-congruence identification and the global fiber margin
explicit.
-/

namespace AttackOnHardyLittlewood

/-- Single capstone for the exact congruence-fiber B-Tier frontier. -/
theorem HARDY_LITTLEWOOD_CONGRUENCE_FIBER_FRONTIER_B_TIER_READY :
    strengthenedPrebuildStatements.primePairHardyLittlewood
        strengthenedPrebuildPair ∧
      strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
        strengthenedPrebuildRegistry ∧
      strengthenedPrebuildStatements.twoFamilyDensityRatio
        strengthenedPrebuildPair strengthenedPrebuildPair := by
  constructor
  · exact STRENGTHENED_CONGRUENCE_FIBER_PREBUILD_ONE_PAIR
  constructor
  · exact STRENGTHENED_CONGRUENCE_FIBER_PREBUILD_FINITE_FAMILY
  · exact STRENGTHENED_CONGRUENCE_FIBER_PREBUILD_TWO_FAMILY

#print axioms AttackOnHardyLittlewood.HARDY_LITTLEWOOD_CONGRUENCE_FIBER_FRONTIER_B_TIER_READY

end AttackOnHardyLittlewood
