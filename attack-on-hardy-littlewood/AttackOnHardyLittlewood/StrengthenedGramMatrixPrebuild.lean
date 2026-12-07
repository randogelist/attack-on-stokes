/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedBilinearOperatorPrebuild
import AttackOnHardyLittlewood.StrengthenedGramMatrixEndpoint

/-!
# Closed prebuild for the Gram-matrix frontier

Every AX and WX proposition is instantiated by `True`. This validates only the
dependency wiring and makes no Gram estimate or Hardy--Littlewood claim.
-/

namespace AttackOnHardyLittlewood

set_option linter.defProp false in
/-- Tautological Gram-matrix frontier used only by the work check. -/
def strengthenedGramMatrixPrebuildInterface :
    StrengthenedGramMatrixFrontierInterface strengthenedPrebuildStatements where
  downstream := strengthenedBilinearOperatorPrebuildInterface
  WX_BLOCK_OFFDIAGONAL_GRAM_DECAY := fun _ _ => True
  WX_GRAM_DECAY_MARGIN := fun _ => True
  blockGramRealization := fun _ _ => True
  blockDiagonalGramControl := fun _ _ => True
  blockSchurControl := fun _ _ => True
  gramRealizationClosure := by
    intro _ _ _ _ _
    trivial
  diagonalGramClosure := by
    intro _ _ _ _
    trivial
  schurControlClosure := by
    intro _ _ _ _ _
    trivial
  bilinearOperatorDecayClosure := by
    intro _ _ _ _ _ _
    trivial
  operatorMarginClosure := by
    intro _ _ _
    trivial

set_option linter.defProp false in
/-- Closed graph, off-diagonal Gram, and margin inputs for the prebuild pair. -/
def strengthenedGramMatrixPrebuildPairInputs :
    StrengthenedGramMatrixPairWorkInputs
      strengthenedGramMatrixPrebuildInterface strengthenedPrebuildPair where
  WX_GRAPH_TRANSPORT_closed := True.intro
  WX_BLOCK_OFFDIAGONAL_GRAM_DECAY_closed := by
    intro _
    trivial
  WX_GRAM_DECAY_MARGIN_closed := True.intro

/-- Closed Gram packets for both entries of the prebuild registry. -/
theorem STRENGTHENED_GRAM_MATRIX_PREBUILD_ALL_WORK_INPUTS :
    AllStrengthenedGramMatrixPairWorkInputs
      strengthenedGramMatrixPrebuildInterface strengthenedPrebuildRegistry := by
  change
    StrengthenedGramMatrixPairWorkInputs
        strengthenedGramMatrixPrebuildInterface strengthenedPrebuildPair ∧
      StrengthenedGramMatrixPairWorkInputs
          strengthenedGramMatrixPrebuildInterface strengthenedPrebuildPair ∧
        True
  exact
    ⟨strengthenedGramMatrixPrebuildPairInputs,
      ⟨strengthenedGramMatrixPrebuildPairInputs, True.intro⟩⟩

/-- The one-pair endpoint traverses the Gram-matrix frontier. -/
theorem STRENGTHENED_GRAM_MATRIX_PREBUILD_ONE_PAIR :
    strengthenedPrebuildStatements.primePairHardyLittlewood
      strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_GRAM_MATRIX
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedGramMatrixPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildAdmission True.intro
    strengthenedGramMatrixPrebuildPairInputs

/-- The finite-family endpoint traverses the Gram-matrix frontier. -/
theorem STRENGTHENED_GRAM_MATRIX_PREBUILD_FINITE_FAMILY :
    strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
      strengthenedPrebuildRegistry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_GRAM_MATRIX
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedGramMatrixPrebuildInterface strengthenedPrebuildRegistry
    STRENGTHENED_PREBUILD_ALL_ADMISSIONS True.intro
    STRENGTHENED_GRAM_MATRIX_PREBUILD_ALL_WORK_INPUTS

/-- The two-family endpoint traverses both Gram-decay packets. -/
theorem STRENGTHENED_GRAM_MATRIX_PREBUILD_TWO_FAMILY :
    strengthenedPrebuildStatements.twoFamilyDensityRatio
      strengthenedPrebuildPair strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_GRAM_MATRIX
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedGramMatrixPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildPair strengthenedPrebuildAdmission
    strengthenedPrebuildAdmission True.intro
    strengthenedGramMatrixPrebuildPairInputs
    strengthenedGramMatrixPrebuildPairInputs

end AttackOnHardyLittlewood
