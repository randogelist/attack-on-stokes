/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedDifferencedCellPrebuild

/-!
# Native work check for the differenced-cell frontier

The capstone checks the one-pair, finite-family, and two-family paths while
keeping every positive shifted-correlation estimate and its global margin
explicit.
-/

namespace AttackOnHardyLittlewood

/-- Single capstone for the shifted-correlation B-Tier frontier. -/
theorem HARDY_LITTLEWOOD_DIFFERENCED_CELL_FRONTIER_B_TIER_READY :
    strengthenedPrebuildStatements.primePairHardyLittlewood
        strengthenedPrebuildPair ∧
      strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
        strengthenedPrebuildRegistry ∧
      strengthenedPrebuildStatements.twoFamilyDensityRatio
        strengthenedPrebuildPair strengthenedPrebuildPair := by
  constructor
  · exact STRENGTHENED_DIFFERENCED_CELL_PREBUILD_ONE_PAIR
  constructor
  · exact STRENGTHENED_DIFFERENCED_CELL_PREBUILD_FINITE_FAMILY
  · exact STRENGTHENED_DIFFERENCED_CELL_PREBUILD_TWO_FAMILY

#print axioms AttackOnHardyLittlewood.HARDY_LITTLEWOOD_DIFFERENCED_CELL_FRONTIER_B_TIER_READY

end AttackOnHardyLittlewood
