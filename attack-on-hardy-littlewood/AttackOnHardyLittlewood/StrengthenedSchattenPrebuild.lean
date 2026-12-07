/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedPrebuild
import AttackOnHardyLittlewood.StrengthenedSchattenEndpoint

/-!
# Closed prebuild for the quantitative Schatten frontier

Every AX and WX proposition is instantiated by `True`.  This validates only
Lean wiring; it is not evidence for graph transport, operator estimates,
summability, AHVRPNT, or Hardy--Littlewood.
-/

namespace AttackOnHardyLittlewood

set_option linter.defProp false in
/-- Tautological lower-level Schatten interface used only by the work check. -/
def strengthenedSchattenPrebuildInterface :
    StrengthenedSchattenFrontierInterface strengthenedPrebuildStatements where
  AX_AHVRPNT := True
  WX_GRAPH_TRANSPORT := fun _ => True
  WX_BLOCK_RANK_CONTROL := fun _ _ => True
  WX_BLOCK_HILBERT_SCHMIDT := fun _ _ => True
  WX_BLOCK_TRACE_DOMINATION := fun _ _ => True
  WX_TAIL_SUMMABILITY := fun _ => True
  fixedDenominatorClosure := by
    intro _ _ _
    trivial
  graphTensorClosure := by
    intro _ _ _
    trivial
  summableSchattenClosure := by
    intro _ _ _ _ _ _ _ _
    trivial

set_option linter.defProp false in
/-- Closed rank, Hilbert--Schmidt, and trace inputs for one block. -/
def strengthenedSchattenPrebuildBlockInputs
    (block : DyadicDenominatorBlock) :
    StrengthenedSchattenBlockInputs strengthenedSchattenPrebuildInterface
      strengthenedPrebuildPair block where
  WX_BLOCK_RANK_CONTROL_closed := True.intro
  WX_BLOCK_HILBERT_SCHMIDT_closed := True.intro
  WX_BLOCK_TRACE_DOMINATION_closed := True.intro

set_option linter.defProp false in
/-- Closed graph, all-block, and tail inputs for the prebuild pair. -/
def strengthenedSchattenPrebuildPairInputs :
    StrengthenedSchattenPairWorkInputs strengthenedSchattenPrebuildInterface
      strengthenedPrebuildPair where
  WX_GRAPH_TRANSPORT_closed := True.intro
  WX_BLOCK_INPUTS_closed := strengthenedSchattenPrebuildBlockInputs
  WX_TAIL_SUMMABILITY_closed := True.intro

/-- Closed lower-level inputs for both entries of the prebuild registry. -/
theorem STRENGTHENED_SCHATTEN_PREBUILD_ALL_WORK_INPUTS :
    AllStrengthenedSchattenPairWorkInputs strengthenedSchattenPrebuildInterface
      strengthenedPrebuildRegistry := by
  change
    StrengthenedSchattenPairWorkInputs strengthenedSchattenPrebuildInterface
        strengthenedPrebuildPair ∧
      StrengthenedSchattenPairWorkInputs strengthenedSchattenPrebuildInterface
          strengthenedPrebuildPair ∧
        True
  exact
    ⟨strengthenedSchattenPrebuildPairInputs,
      ⟨strengthenedSchattenPrebuildPairInputs, True.intro⟩⟩

/-- The one-pair endpoint traverses the quantitative Schatten frontier. -/
theorem STRENGTHENED_SCHATTEN_PREBUILD_ONE_PAIR :
    strengthenedPrebuildStatements.primePairHardyLittlewood
      strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_SCHATTEN
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedSchattenPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildAdmission True.intro
    strengthenedSchattenPrebuildPairInputs

/-- The recursive finite-family endpoint traverses the lower-level frontier. -/
theorem STRENGTHENED_SCHATTEN_PREBUILD_FINITE_FAMILY :
    strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
      strengthenedPrebuildRegistry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_SCHATTEN
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedSchattenPrebuildInterface strengthenedPrebuildRegistry
    STRENGTHENED_PREBUILD_ALL_ADMISSIONS True.intro
    STRENGTHENED_SCHATTEN_PREBUILD_ALL_WORK_INPUTS

/-- The two-family endpoint traverses both lower-level work packets. -/
theorem STRENGTHENED_SCHATTEN_PREBUILD_TWO_FAMILY :
    strengthenedPrebuildStatements.twoFamilyDensityRatio
      strengthenedPrebuildPair strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_SCHATTEN
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedSchattenPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildPair strengthenedPrebuildAdmission
    strengthenedPrebuildAdmission True.intro
    strengthenedSchattenPrebuildPairInputs
    strengthenedSchattenPrebuildPairInputs

end AttackOnHardyLittlewood
