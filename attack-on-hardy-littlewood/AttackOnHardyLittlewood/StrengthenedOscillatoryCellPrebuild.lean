/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedGramEntryPrebuild
import AttackOnHardyLittlewood.StrengthenedOscillatoryCellEndpoint

/-!
# Closed prebuild for the oscillatory-cell frontier

Every AX and WX proposition is instantiated by `True`. This validates only the
dependency wiring and makes no oscillatory estimate or Hardy--Littlewood claim.
-/

namespace AttackOnHardyLittlewood

set_option linter.defProp false in
/-- Tautological oscillatory-cell frontier used only by the work check. -/
def strengthenedOscillatoryCellPrebuildInterface :
    StrengthenedOscillatoryCellFrontierInterface
      strengthenedPrebuildStatements where
  downstream := strengthenedGramEntryPrebuildInterface
  WX_CELL_OSCILLATORY_CANCELLATION := fun _ _ _ => True
  WX_OSCILLATORY_DECAY_MARGIN := fun _ => True
  cellPhaseRealization := fun _ _ _ => True
  cellPhaseSeparation := fun _ _ _ => True
  cellAmplitudeNormalization := fun _ _ _ => True
  phaseRealizationClosure := by
    intro _ _ _ _ _ _
    trivial
  phaseSeparationClosure := by
    intro _ _ _ _ _
    trivial
  amplitudeNormalizationClosure := by
    intro _ _ _ _ _
    trivial
  gramEntryDecayClosure := by
    intro _ _ _ _ _ _ _
    trivial
  entryMarginClosure := by
    intro _ _ _
    trivial

set_option linter.defProp false in
/-- Closed graph, oscillatory cancellation, and margin inputs. -/
def strengthenedOscillatoryCellPrebuildPairInputs :
    StrengthenedOscillatoryCellPairWorkInputs
      strengthenedOscillatoryCellPrebuildInterface strengthenedPrebuildPair where
  WX_GRAPH_TRANSPORT_closed := True.intro
  WX_CELL_OSCILLATORY_CANCELLATION_closed := by
    intro _ _
    trivial
  WX_OSCILLATORY_DECAY_MARGIN_closed := True.intro

/-- Closed oscillatory packets for both entries of the prebuild registry. -/
theorem STRENGTHENED_OSCILLATORY_CELL_PREBUILD_ALL_WORK_INPUTS :
    AllStrengthenedOscillatoryCellPairWorkInputs
      strengthenedOscillatoryCellPrebuildInterface
      strengthenedPrebuildRegistry := by
  change
    StrengthenedOscillatoryCellPairWorkInputs
        strengthenedOscillatoryCellPrebuildInterface strengthenedPrebuildPair ∧
      StrengthenedOscillatoryCellPairWorkInputs
          strengthenedOscillatoryCellPrebuildInterface strengthenedPrebuildPair ∧
        True
  exact
    ⟨strengthenedOscillatoryCellPrebuildPairInputs,
      ⟨strengthenedOscillatoryCellPrebuildPairInputs, True.intro⟩⟩

/-- The one-pair endpoint traverses the oscillatory-cell frontier. -/
theorem STRENGTHENED_OSCILLATORY_CELL_PREBUILD_ONE_PAIR :
    strengthenedPrebuildStatements.primePairHardyLittlewood
      strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_OSCILLATORY_CELL
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedOscillatoryCellPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildAdmission True.intro
    strengthenedOscillatoryCellPrebuildPairInputs

/-- The finite-family endpoint traverses the oscillatory-cell frontier. -/
theorem STRENGTHENED_OSCILLATORY_CELL_PREBUILD_FINITE_FAMILY :
    strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
      strengthenedPrebuildRegistry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_OSCILLATORY_CELL
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedOscillatoryCellPrebuildInterface strengthenedPrebuildRegistry
    STRENGTHENED_PREBUILD_ALL_ADMISSIONS True.intro
    STRENGTHENED_OSCILLATORY_CELL_PREBUILD_ALL_WORK_INPUTS

/-- The two-family endpoint traverses both oscillatory packets. -/
theorem STRENGTHENED_OSCILLATORY_CELL_PREBUILD_TWO_FAMILY :
    strengthenedPrebuildStatements.twoFamilyDensityRatio
      strengthenedPrebuildPair strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_OSCILLATORY_CELL
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedOscillatoryCellPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildPair strengthenedPrebuildAdmission
    strengthenedPrebuildAdmission True.intro
    strengthenedOscillatoryCellPrebuildPairInputs
    strengthenedOscillatoryCellPrebuildPairInputs

end AttackOnHardyLittlewood
