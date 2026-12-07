/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedTypeIIPrebuild
import AttackOnHardyLittlewood.StrengthenedBilinearOperatorEndpoint

/-!
# Closed prebuild for the normalized bilinear-operator frontier

Every AX and WX proposition is instantiated by `True`. This validates only the
dependency wiring and makes no bilinear estimate or Hardy--Littlewood claim.
-/

namespace AttackOnHardyLittlewood

set_option linter.defProp false in
/-- Tautological normalized bilinear frontier used only by the work check. -/
def strengthenedBilinearOperatorPrebuildInterface :
    StrengthenedBilinearOperatorFrontierInterface
      strengthenedPrebuildStatements where
  downstream := strengthenedTypeIIPrebuildInterface
  WX_BLOCK_BILINEAR_OPERATOR_DECAY := fun _ _ => True
  WX_BILINEAR_OPERATOR_DECAY_MARGIN := fun _ => True
  blockTypeIIKernelRealization := fun _ _ => True
  blockCoefficientNormalization := fun _ _ => True
  typeIIKernelRealizationClosure := by
    intro _ _ _ _ _
    trivial
  coefficientNormalizationClosure := by
    intro _ _ _ _
    trivial
  typeIIDispersionClosure := by
    intro _ _ _ _ _
    trivial
  typeIIMarginClosure := by
    intro _ _ _
    trivial

set_option linter.defProp false in
/-- Closed graph, operator-decay, and margin inputs for the prebuild pair. -/
def strengthenedBilinearOperatorPrebuildPairInputs :
    StrengthenedBilinearOperatorPairWorkInputs
      strengthenedBilinearOperatorPrebuildInterface strengthenedPrebuildPair where
  WX_GRAPH_TRANSPORT_closed := True.intro
  WX_BLOCK_BILINEAR_OPERATOR_DECAY_closed := by
    intro _
    trivial
  WX_BILINEAR_OPERATOR_DECAY_MARGIN_closed := True.intro

/-- Closed normalized bilinear packets for both registry entries. -/
theorem STRENGTHENED_BILINEAR_OPERATOR_PREBUILD_ALL_WORK_INPUTS :
    AllStrengthenedBilinearOperatorPairWorkInputs
      strengthenedBilinearOperatorPrebuildInterface
      strengthenedPrebuildRegistry := by
  change
    StrengthenedBilinearOperatorPairWorkInputs
        strengthenedBilinearOperatorPrebuildInterface strengthenedPrebuildPair ∧
      StrengthenedBilinearOperatorPairWorkInputs
          strengthenedBilinearOperatorPrebuildInterface strengthenedPrebuildPair ∧
        True
  exact
    ⟨strengthenedBilinearOperatorPrebuildPairInputs,
      ⟨strengthenedBilinearOperatorPrebuildPairInputs, True.intro⟩⟩

/-- The one-pair endpoint traverses the normalized bilinear frontier. -/
theorem STRENGTHENED_BILINEAR_OPERATOR_PREBUILD_ONE_PAIR :
    strengthenedPrebuildStatements.primePairHardyLittlewood
      strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_BILINEAR_OPERATOR
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedBilinearOperatorPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildAdmission True.intro
    strengthenedBilinearOperatorPrebuildPairInputs

/-- The finite-family endpoint traverses the normalized bilinear frontier. -/
theorem STRENGTHENED_BILINEAR_OPERATOR_PREBUILD_FINITE_FAMILY :
    strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
      strengthenedPrebuildRegistry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_BILINEAR_OPERATOR
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedBilinearOperatorPrebuildInterface strengthenedPrebuildRegistry
    STRENGTHENED_PREBUILD_ALL_ADMISSIONS True.intro
    STRENGTHENED_BILINEAR_OPERATOR_PREBUILD_ALL_WORK_INPUTS

/-- The two-family endpoint traverses both normalized bilinear packets. -/
theorem STRENGTHENED_BILINEAR_OPERATOR_PREBUILD_TWO_FAMILY :
    strengthenedPrebuildStatements.twoFamilyDensityRatio
      strengthenedPrebuildPair strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_BILINEAR_OPERATOR
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedBilinearOperatorPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildPair strengthenedPrebuildAdmission
    strengthenedPrebuildAdmission True.intro
    strengthenedBilinearOperatorPrebuildPairInputs
    strengthenedBilinearOperatorPrebuildPairInputs

end AttackOnHardyLittlewood
