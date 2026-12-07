/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedResidueMultiplicityPrebuild

/-!
# Native work check for the residue-multiplicity frontier

The capstone checks the one-pair, finite-family, and two-family paths while
keeping every modular residue-multiplicity estimate and its global spacing
margin explicit.
-/

namespace AttackOnHardyLittlewood

/-- Single capstone for the residue-multiplicity B-Tier frontier. -/
theorem HARDY_LITTLEWOOD_RESIDUE_MULTIPLICITY_FRONTIER_B_TIER_READY :
    strengthenedPrebuildStatements.primePairHardyLittlewood
        strengthenedPrebuildPair ∧
      strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
        strengthenedPrebuildRegistry ∧
      strengthenedPrebuildStatements.twoFamilyDensityRatio
        strengthenedPrebuildPair strengthenedPrebuildPair := by
  constructor
  · exact STRENGTHENED_RESIDUE_MULTIPLICITY_PREBUILD_ONE_PAIR
  constructor
  · exact STRENGTHENED_RESIDUE_MULTIPLICITY_PREBUILD_FINITE_FAMILY
  · exact STRENGTHENED_RESIDUE_MULTIPLICITY_PREBUILD_TWO_FAMILY

#print axioms AttackOnHardyLittlewood.HARDY_LITTLEWOOD_RESIDUE_MULTIPLICITY_FRONTIER_B_TIER_READY

end AttackOnHardyLittlewood
