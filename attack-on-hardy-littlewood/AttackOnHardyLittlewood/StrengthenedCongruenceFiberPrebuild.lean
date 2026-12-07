/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedResidueMultiplicityPrebuild
import AttackOnHardyLittlewood.StrengthenedCongruenceFiberEndpoint

/-!
# Closed prebuild for the congruence-fiber frontier

Every AX and WX proposition is instantiated by `True`.  The concrete fiber is
the harmless congruence `n = 0 (mod 1)`.  This validates only dependency wiring
and makes no congruence-counting or Hardy--Littlewood claim.
-/

namespace AttackOnHardyLittlewood

/-- Trivial positive-modulus congruence data for the synthetic work check. -/
def strengthenedCongruenceFiberPrebuildData : AffineCongruenceFiber where
  coefficient := 1
  target := 0
  modulus := 1
  modulusPositive := by decide

set_option linter.defProp false in
/-- Tautological congruence-fiber frontier used only by the work check. -/
def strengthenedCongruenceFiberPrebuildInterface :
    StrengthenedCongruenceFiberFrontierInterface
      strengthenedPrebuildStatements where
  downstream := strengthenedResidueMultiplicityPrebuildInterface
  congruenceFiber := fun _ _ _ _ _ => strengthenedCongruenceFiberPrebuildData
  WX_PHASE_AFFINE_CONGRUENCE := fun _ _ _ _ _ => True
  WX_CONGRUENCE_FIBER_MARGIN := fun _ => True
  affineCongruenceRealization := fun _ _ _ _ _ => True
  determinantCoefficientIdentification := fun _ _ _ _ _ => True
  congruenceGcdControl := fun _ _ _ _ _ => True
  congruenceSolvabilityClassification := fun _ _ _ _ _ => True
  exactCongruenceFiberCardinality := fun _ _ _ _ _ => True
  residueWindowFiberBound := fun _ _ _ _ _ => True
  affineCongruenceRealizationClosure := by
    intro _ _ _ _ _ _ _ _
    trivial
  determinantCoefficientClosure := by
    intro _ _ _ _ _ _
    trivial
  gcdControlClosure := by
    intro _ _ _ _ _ _ _
    trivial
  solvabilityClassificationClosure := by
    intro _ _ _ _ _ _ _
    trivial
  exactFiberCardinalityClosure := by
    intro _ _ _ _ _ _ _
    trivial
  residueWindowFiberBoundClosure := by
    intro _ _ _ _ _ _ _ _
    trivial
  residueMultiplicityClosure := by
    intro _ _ _ _ _ _ _ _ _ _ _
    trivial
  residueMultiplicityMarginClosure := by
    intro _ _ _
    trivial

set_option linter.defProp false in
/-- Closed graph, affine-congruence, and fiber-margin inputs. -/
def strengthenedCongruenceFiberPrebuildPairInputs :
    StrengthenedCongruenceFiberPairWorkInputs
      strengthenedCongruenceFiberPrebuildInterface strengthenedPrebuildPair where
  WX_GRAPH_TRANSPORT_closed := True.intro
  WX_PHASE_AFFINE_CONGRUENCE_closed := by
    intro _ _ _ _
    trivial
  WX_CONGRUENCE_FIBER_MARGIN_closed := True.intro

/-- Closed congruence packets for both entries of the prebuild registry. -/
theorem STRENGTHENED_CONGRUENCE_FIBER_PREBUILD_ALL_WORK_INPUTS :
    AllStrengthenedCongruenceFiberPairWorkInputs
      strengthenedCongruenceFiberPrebuildInterface
      strengthenedPrebuildRegistry := by
  change
    StrengthenedCongruenceFiberPairWorkInputs
        strengthenedCongruenceFiberPrebuildInterface strengthenedPrebuildPair ∧
      StrengthenedCongruenceFiberPairWorkInputs
          strengthenedCongruenceFiberPrebuildInterface strengthenedPrebuildPair ∧
        True
  exact
    ⟨strengthenedCongruenceFiberPrebuildPairInputs,
      ⟨strengthenedCongruenceFiberPrebuildPairInputs, True.intro⟩⟩

/-- The one-pair endpoint traverses the congruence-fiber frontier. -/
theorem STRENGTHENED_CONGRUENCE_FIBER_PREBUILD_ONE_PAIR :
    strengthenedPrebuildStatements.primePairHardyLittlewood
      strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_CONGRUENCE_FIBER
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedCongruenceFiberPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildAdmission True.intro
    strengthenedCongruenceFiberPrebuildPairInputs

/-- The finite-family endpoint traverses the congruence-fiber frontier. -/
theorem STRENGTHENED_CONGRUENCE_FIBER_PREBUILD_FINITE_FAMILY :
    strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
      strengthenedPrebuildRegistry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_CONGRUENCE_FIBER
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedCongruenceFiberPrebuildInterface strengthenedPrebuildRegistry
    STRENGTHENED_PREBUILD_ALL_ADMISSIONS True.intro
    STRENGTHENED_CONGRUENCE_FIBER_PREBUILD_ALL_WORK_INPUTS

/-- The two-family endpoint traverses both congruence-fiber packets. -/
theorem STRENGTHENED_CONGRUENCE_FIBER_PREBUILD_TWO_FAMILY :
    strengthenedPrebuildStatements.twoFamilyDensityRatio
      strengthenedPrebuildPair strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_CONGRUENCE_FIBER
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedCongruenceFiberPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildPair strengthenedPrebuildAdmission
    strengthenedPrebuildAdmission True.intro
    strengthenedCongruenceFiberPrebuildPairInputs
    strengthenedCongruenceFiberPrebuildPairInputs

end AttackOnHardyLittlewood
