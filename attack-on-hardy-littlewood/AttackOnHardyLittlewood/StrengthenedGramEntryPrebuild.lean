/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedGramMatrixPrebuild
import AttackOnHardyLittlewood.StrengthenedGramEntryEndpoint

/-!
# Closed prebuild for the entrywise Gram frontier

Every AX and WX proposition is instantiated by `True`. This validates only the
dependency wiring and makes no entrywise Gram estimate or Hardy--Littlewood
claim.
-/

namespace AttackOnHardyLittlewood

set_option linter.defProp false in
/-- Tautological entrywise Gram frontier used only by the work check. -/
def strengthenedGramEntryPrebuildInterface :
    StrengthenedGramEntryFrontierInterface strengthenedPrebuildStatements where
  downstream := strengthenedGramMatrixPrebuildInterface
  WX_CELL_GRAM_ENTRY_DECAY := fun _ _ _ => True
  WX_ENTRY_DECAY_MARGIN := fun _ => True
  blockGramEntryRealization := fun _ _ => True
  blockCellPacking := fun _ _ => True
  gramEntryRealizationClosure := by
    intro _ _ _ _ _
    trivial
  cellPackingClosure := by
    intro _ _ _ _
    trivial
  offDiagonalGramClosure := by
    intro _ _ _ _ _ _
    trivial
  gramMarginClosure := by
    intro _ _ _
    trivial

set_option linter.defProp false in
/-- Closed graph, entrywise decay, and margin inputs for the prebuild pair. -/
def strengthenedGramEntryPrebuildPairInputs :
    StrengthenedGramEntryPairWorkInputs
      strengthenedGramEntryPrebuildInterface strengthenedPrebuildPair where
  WX_GRAPH_TRANSPORT_closed := True.intro
  WX_CELL_GRAM_ENTRY_DECAY_closed := by
    intro _ _
    trivial
  WX_ENTRY_DECAY_MARGIN_closed := True.intro

/-- Closed entrywise Gram packets for both entries of the prebuild registry. -/
theorem STRENGTHENED_GRAM_ENTRY_PREBUILD_ALL_WORK_INPUTS :
    AllStrengthenedGramEntryPairWorkInputs
      strengthenedGramEntryPrebuildInterface strengthenedPrebuildRegistry := by
  change
    StrengthenedGramEntryPairWorkInputs
        strengthenedGramEntryPrebuildInterface strengthenedPrebuildPair ∧
      StrengthenedGramEntryPairWorkInputs
          strengthenedGramEntryPrebuildInterface strengthenedPrebuildPair ∧
        True
  exact
    ⟨strengthenedGramEntryPrebuildPairInputs,
      ⟨strengthenedGramEntryPrebuildPairInputs, True.intro⟩⟩

/-- The one-pair endpoint traverses the entrywise Gram frontier. -/
theorem STRENGTHENED_GRAM_ENTRY_PREBUILD_ONE_PAIR :
    strengthenedPrebuildStatements.primePairHardyLittlewood
      strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_GRAM_ENTRY
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedGramEntryPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildAdmission True.intro
    strengthenedGramEntryPrebuildPairInputs

/-- The finite-family endpoint traverses the entrywise Gram frontier. -/
theorem STRENGTHENED_GRAM_ENTRY_PREBUILD_FINITE_FAMILY :
    strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
      strengthenedPrebuildRegistry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_GRAM_ENTRY
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedGramEntryPrebuildInterface strengthenedPrebuildRegistry
    STRENGTHENED_PREBUILD_ALL_ADMISSIONS True.intro
    STRENGTHENED_GRAM_ENTRY_PREBUILD_ALL_WORK_INPUTS

/-- The two-family endpoint traverses both entrywise Gram packets. -/
theorem STRENGTHENED_GRAM_ENTRY_PREBUILD_TWO_FAMILY :
    strengthenedPrebuildStatements.twoFamilyDensityRatio
      strengthenedPrebuildPair strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_GRAM_ENTRY
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedGramEntryPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildPair strengthenedPrebuildAdmission
    strengthenedPrebuildAdmission True.intro
    strengthenedGramEntryPrebuildPairInputs
    strengthenedGramEntryPrebuildPairInputs

end AttackOnHardyLittlewood
