/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedPhaseIncrementPrebuild
import AttackOnHardyLittlewood.StrengthenedResidueMultiplicityEndpoint

/-!
# Closed prebuild for the residue-multiplicity frontier

Every AX and WX proposition is instantiated by `True`. This validates only the
dependency wiring and makes no modular-counting or Hardy--Littlewood claim.
-/

namespace AttackOnHardyLittlewood

set_option linter.defProp false in
/-- Tautological residue-multiplicity frontier used only by the work check. -/
def strengthenedResidueMultiplicityPrebuildInterface :
    StrengthenedResidueMultiplicityFrontierInterface
      strengthenedPrebuildStatements where
  downstream := strengthenedPhaseIncrementPrebuildInterface
  WX_PHASE_RESIDUE_MULTIPLICITY := fun _ _ _ _ _ => True
  WX_RESIDUE_MULTIPLICITY_MARGIN := fun _ => True
  shiftedPhaseRationalization := fun _ _ _ _ _ => True
  reducedPhaseModulus := fun _ _ _ _ _ => True
  resonanceResidueWindow := fun _ _ _ _ _ => True
  residueWindowPacking := fun _ _ _ _ _ => True
  phaseRationalizationClosure := by
    intro _ _ _ _ _ _ _
    trivial
  reducedModulusClosure := by
    intro _ _ _ _ _ _
    trivial
  resonanceWindowClosure := by
    intro _ _ _ _ _ _ _
    trivial
  residuePackingClosure := by
    intro _ _ _ _ _ _ _
    trivial
  resonantCountClosure := by
    intro _ _ _ _ _ _ _ _ _ _
    trivial
  phaseIncrementMarginClosure := by
    intro _ _ _
    trivial

set_option linter.defProp false in
/-- Closed graph, residue-multiplicity, and spacing-margin inputs. -/
def strengthenedResidueMultiplicityPrebuildPairInputs :
    StrengthenedResidueMultiplicityPairWorkInputs
      strengthenedResidueMultiplicityPrebuildInterface strengthenedPrebuildPair where
  WX_GRAPH_TRANSPORT_closed := True.intro
  WX_PHASE_RESIDUE_MULTIPLICITY_closed := by
    intro _ _ _ _
    trivial
  WX_RESIDUE_MULTIPLICITY_MARGIN_closed := True.intro

/-- Closed modular packets for both entries of the prebuild registry. -/
theorem STRENGTHENED_RESIDUE_MULTIPLICITY_PREBUILD_ALL_WORK_INPUTS :
    AllStrengthenedResidueMultiplicityPairWorkInputs
      strengthenedResidueMultiplicityPrebuildInterface
      strengthenedPrebuildRegistry := by
  change
    StrengthenedResidueMultiplicityPairWorkInputs
        strengthenedResidueMultiplicityPrebuildInterface strengthenedPrebuildPair ∧
      StrengthenedResidueMultiplicityPairWorkInputs
          strengthenedResidueMultiplicityPrebuildInterface strengthenedPrebuildPair ∧
        True
  exact
    ⟨strengthenedResidueMultiplicityPrebuildPairInputs,
      ⟨strengthenedResidueMultiplicityPrebuildPairInputs, True.intro⟩⟩

/-- The one-pair endpoint traverses the residue-multiplicity frontier. -/
theorem STRENGTHENED_RESIDUE_MULTIPLICITY_PREBUILD_ONE_PAIR :
    strengthenedPrebuildStatements.primePairHardyLittlewood
      strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_RESIDUE_MULTIPLICITY
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedResidueMultiplicityPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildAdmission True.intro
    strengthenedResidueMultiplicityPrebuildPairInputs

/-- The finite-family endpoint traverses the residue-multiplicity frontier. -/
theorem STRENGTHENED_RESIDUE_MULTIPLICITY_PREBUILD_FINITE_FAMILY :
    strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
      strengthenedPrebuildRegistry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_RESIDUE_MULTIPLICITY
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedResidueMultiplicityPrebuildInterface strengthenedPrebuildRegistry
    STRENGTHENED_PREBUILD_ALL_ADMISSIONS True.intro
    STRENGTHENED_RESIDUE_MULTIPLICITY_PREBUILD_ALL_WORK_INPUTS

/-- The two-family endpoint traverses both residue-multiplicity packets. -/
theorem STRENGTHENED_RESIDUE_MULTIPLICITY_PREBUILD_TWO_FAMILY :
    strengthenedPrebuildStatements.twoFamilyDensityRatio
      strengthenedPrebuildPair strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_RESIDUE_MULTIPLICITY
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedResidueMultiplicityPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildPair strengthenedPrebuildAdmission
    strengthenedPrebuildAdmission True.intro
    strengthenedResidueMultiplicityPrebuildPairInputs
    strengthenedResidueMultiplicityPrebuildPairInputs

end AttackOnHardyLittlewood
