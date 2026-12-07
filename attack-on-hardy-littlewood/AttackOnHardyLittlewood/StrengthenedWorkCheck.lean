/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedPrebuild

/-!
# Strengthened Hardy--Littlewood AX/WX work check

This target forces Lean through the one-pair, finite-family, and two-family
receivers with synthetic `AX_AHVRPNT` and `WX_TWO_POINT_INPUT` witnesses.
Success verifies only proposition-level assembly and does not promote WX inputs.
-/

namespace AttackOnHardyLittlewood

/-- Single capstone for the strengthened B-Tier spine. -/
theorem HARDY_LITTLEWOOD_STRENGTHENED_B_TIER_SPINE_READY :
    strengthenedPrebuildStatements.primePairHardyLittlewood
        strengthenedPrebuildPair ∧
      strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
        strengthenedPrebuildRegistry ∧
      strengthenedPrebuildStatements.twoFamilyDensityRatio
        strengthenedPrebuildPair strengthenedPrebuildPair := by
  constructor
  · exact STRENGTHENED_PREBUILD_ONE_PAIR
  constructor
  · exact STRENGTHENED_PREBUILD_FINITE_FAMILY
  · exact STRENGTHENED_PREBUILD_TWO_FAMILY

#print axioms AttackOnHardyLittlewood.HARDY_LITTLEWOOD_STRENGTHENED_B_TIER_SPINE_READY

end AttackOnHardyLittlewood
