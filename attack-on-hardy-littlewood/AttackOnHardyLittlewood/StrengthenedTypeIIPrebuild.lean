/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedLargeSievePrebuild
import AttackOnHardyLittlewood.StrengthenedTypeIIEndpoint

/-!
# Closed prebuild for the Type-II dispersion frontier

Every AX and WX proposition is instantiated by `True`.  This validates only
the dependency wiring and makes no Type-II or Hardy--Littlewood claim.
-/

namespace AttackOnHardyLittlewood

set_option linter.defProp false in
/-- Tautological Type-II frontier used only by the work check. -/
def strengthenedTypeIIPrebuildInterface :
    StrengthenedTypeIIFrontierInterface strengthenedPrebuildStatements where
  downstream := strengthenedLargeSievePrebuildInterface
  WX_BLOCK_TYPE_II_DISPERSION := fun _ _ => True
  WX_TYPE_II_DECAY_MARGIN := fun _ => True
  blockVaughanDecomposition := fun _ _ => True
  blockTypeIControl := fun _ _ => True
  vaughanDecompositionClosure := by
    intro _ _ _ _
    trivial
  typeIControlClosure := by
    intro _ _ _ _
    trivial
  affineLargeSieveClosure := by
    intro _ _ _ _ _
    trivial
  largeSieveMarginClosure := by
    intro _ _ _
    trivial

set_option linter.defProp false in
/-- Closed graph, Type-II block, and margin inputs. -/
def strengthenedTypeIIPrebuildPairInputs :
    StrengthenedTypeIIPairWorkInputs
      strengthenedTypeIIPrebuildInterface strengthenedPrebuildPair where
  WX_GRAPH_TRANSPORT_closed := True.intro
  WX_BLOCK_TYPE_II_DISPERSION_closed := by
    intro _
    trivial
  WX_TYPE_II_DECAY_MARGIN_closed := True.intro

/-- Closed Type-II packets for both entries of the prebuild registry. -/
theorem STRENGTHENED_TYPE_II_PREBUILD_ALL_WORK_INPUTS :
    AllStrengthenedTypeIIPairWorkInputs strengthenedTypeIIPrebuildInterface
      strengthenedPrebuildRegistry := by
  change
    StrengthenedTypeIIPairWorkInputs
        strengthenedTypeIIPrebuildInterface strengthenedPrebuildPair ∧
      StrengthenedTypeIIPairWorkInputs
          strengthenedTypeIIPrebuildInterface strengthenedPrebuildPair ∧
        True
  exact
    ⟨strengthenedTypeIIPrebuildPairInputs,
      ⟨strengthenedTypeIIPrebuildPairInputs, True.intro⟩⟩

/-- The one-pair endpoint traverses the Type-II frontier. -/
theorem STRENGTHENED_TYPE_II_PREBUILD_ONE_PAIR :
    strengthenedPrebuildStatements.primePairHardyLittlewood
      strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_TYPE_II
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedTypeIIPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildAdmission True.intro
    strengthenedTypeIIPrebuildPairInputs

/-- The finite-family endpoint traverses the Type-II frontier. -/
theorem STRENGTHENED_TYPE_II_PREBUILD_FINITE_FAMILY :
    strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
      strengthenedPrebuildRegistry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_TYPE_II
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedTypeIIPrebuildInterface strengthenedPrebuildRegistry
    STRENGTHENED_PREBUILD_ALL_ADMISSIONS True.intro
    STRENGTHENED_TYPE_II_PREBUILD_ALL_WORK_INPUTS

/-- The two-family endpoint traverses both Type-II packets. -/
theorem STRENGTHENED_TYPE_II_PREBUILD_TWO_FAMILY :
    strengthenedPrebuildStatements.twoFamilyDensityRatio
      strengthenedPrebuildPair strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_TYPE_II
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedTypeIIPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildPair strengthenedPrebuildAdmission
    strengthenedPrebuildAdmission True.intro
    strengthenedTypeIIPrebuildPairInputs strengthenedTypeIIPrebuildPairInputs

end AttackOnHardyLittlewood
