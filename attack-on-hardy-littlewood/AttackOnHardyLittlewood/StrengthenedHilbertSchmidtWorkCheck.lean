/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedHilbertSchmidtPrebuild

/-!
# Native work check for the Hilbert--Schmidt decay frontier

The capstone checks the one-pair, finite-family, and two-family paths while
leaving only graph transport, blockwise Hilbert--Schmidt decay, and the global
decay margin as WX inputs in the source contract.
-/

namespace AttackOnHardyLittlewood

/-- Single capstone for the reduced Hilbert--Schmidt B-Tier frontier. -/
theorem HARDY_LITTLEWOOD_HILBERT_SCHMIDT_FRONTIER_B_TIER_READY :
    strengthenedPrebuildStatements.primePairHardyLittlewood
        strengthenedPrebuildPair ∧
      strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
        strengthenedPrebuildRegistry ∧
      strengthenedPrebuildStatements.twoFamilyDensityRatio
        strengthenedPrebuildPair strengthenedPrebuildPair := by
  constructor
  · exact STRENGTHENED_HILBERT_SCHMIDT_PREBUILD_ONE_PAIR
  constructor
  · exact STRENGTHENED_HILBERT_SCHMIDT_PREBUILD_FINITE_FAMILY
  · exact STRENGTHENED_HILBERT_SCHMIDT_PREBUILD_TWO_FAMILY

#print axioms AttackOnHardyLittlewood.HARDY_LITTLEWOOD_HILBERT_SCHMIDT_FRONTIER_B_TIER_READY

end AttackOnHardyLittlewood
