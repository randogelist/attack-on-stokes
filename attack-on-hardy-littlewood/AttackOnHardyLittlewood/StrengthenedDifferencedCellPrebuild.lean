/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedOscillatoryCellPrebuild
import AttackOnHardyLittlewood.StrengthenedDifferencedCellEndpoint

/-!
# Closed prebuild for the differenced-cell frontier

Every AX and WX proposition is instantiated by `True`. This validates only the
dependency wiring and makes no shifted-correlation or Hardy--Littlewood claim.
-/

namespace AttackOnHardyLittlewood

set_option linter.defProp false in
/-- Tautological differenced-cell frontier used only by the work check. -/
def strengthenedDifferencedCellPrebuildInterface :
    StrengthenedDifferencedCellFrontierInterface
      strengthenedPrebuildStatements where
  downstream := strengthenedOscillatoryCellPrebuildInterface
  WX_SHIFTED_CELL_CORRELATION_DECAY := fun _ _ _ _ => True
  WX_DIFFERENCING_DECAY_MARGIN := fun _ => True
  cellDifferencingRealization := fun _ _ _ => True
  cellZeroShiftEnergyControl := fun _ _ _ => True
  cellShiftPacking := fun _ _ _ => True
  differencingRealizationClosure := by
    intro _ _ _ _ _ _
    trivial
  zeroShiftEnergyClosure := by
    intro _ _ _ _ _
    trivial
  shiftPackingClosure := by
    intro _ _ _ _ _
    trivial
  oscillatoryCancellationClosure := by
    intro _ _ _ _ _ _ _ _ _ _ _
    trivial
  oscillatoryMarginClosure := by
    intro _ _ _
    trivial

set_option linter.defProp false in
/-- Closed graph, shifted-correlation, and differencing-margin inputs. -/
def strengthenedDifferencedCellPrebuildPairInputs :
    StrengthenedDifferencedCellPairWorkInputs
      strengthenedDifferencedCellPrebuildInterface strengthenedPrebuildPair where
  WX_GRAPH_TRANSPORT_closed := True.intro
  WX_SHIFTED_CELL_CORRELATION_DECAY_closed := by
    intro _ _ _
    trivial
  WX_DIFFERENCING_DECAY_MARGIN_closed := True.intro

/-- Closed shifted packets for both entries of the prebuild registry. -/
theorem STRENGTHENED_DIFFERENCED_CELL_PREBUILD_ALL_WORK_INPUTS :
    AllStrengthenedDifferencedCellPairWorkInputs
      strengthenedDifferencedCellPrebuildInterface
      strengthenedPrebuildRegistry := by
  change
    StrengthenedDifferencedCellPairWorkInputs
        strengthenedDifferencedCellPrebuildInterface strengthenedPrebuildPair ∧
      StrengthenedDifferencedCellPairWorkInputs
          strengthenedDifferencedCellPrebuildInterface strengthenedPrebuildPair ∧
        True
  exact
    ⟨strengthenedDifferencedCellPrebuildPairInputs,
      ⟨strengthenedDifferencedCellPrebuildPairInputs, True.intro⟩⟩

/-- The one-pair endpoint traverses the differenced-cell frontier. -/
theorem STRENGTHENED_DIFFERENCED_CELL_PREBUILD_ONE_PAIR :
    strengthenedPrebuildStatements.primePairHardyLittlewood
      strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_DIFFERENCED_CELL
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedDifferencedCellPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildAdmission True.intro
    strengthenedDifferencedCellPrebuildPairInputs

/-- The finite-family endpoint traverses the differenced-cell frontier. -/
theorem STRENGTHENED_DIFFERENCED_CELL_PREBUILD_FINITE_FAMILY :
    strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
      strengthenedPrebuildRegistry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_DIFFERENCED_CELL
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedDifferencedCellPrebuildInterface strengthenedPrebuildRegistry
    STRENGTHENED_PREBUILD_ALL_ADMISSIONS True.intro
    STRENGTHENED_DIFFERENCED_CELL_PREBUILD_ALL_WORK_INPUTS

/-- The two-family endpoint traverses both shifted-correlation packets. -/
theorem STRENGTHENED_DIFFERENCED_CELL_PREBUILD_TWO_FAMILY :
    strengthenedPrebuildStatements.twoFamilyDensityRatio
      strengthenedPrebuildPair strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_DIFFERENCED_CELL
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedDifferencedCellPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildPair strengthenedPrebuildAdmission
    strengthenedPrebuildAdmission True.intro
    strengthenedDifferencedCellPrebuildPairInputs
    strengthenedDifferencedCellPrebuildPairInputs

end AttackOnHardyLittlewood
