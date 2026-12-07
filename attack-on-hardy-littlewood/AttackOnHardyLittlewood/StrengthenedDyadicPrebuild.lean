/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedPrebuild
import AttackOnHardyLittlewood.StrengthenedDyadicEndpoint

/-!
# Closed prebuild for the decomposed dyadic frontier

Every proposition below is instantiated by `True`.  This validates only the
AX/WX wiring and the registry recursion.  It is not evidence for AHVRPNT,
graph transport, a Schatten estimate, summability, or Hardy--Littlewood.
-/

namespace AttackOnHardyLittlewood

set_option linter.defProp false in
/-- Tautological dyadic frontier used only by the native work check. -/
def strengthenedDyadicPrebuildInterface :
    StrengthenedDyadicFrontierInterface strengthenedPrebuildStatements where
  AX_AHVRPNT := True
  WX_GRAPH_TRANSPORT := fun _ => True
  WX_BLOCK_SCHATTEN := fun _ _ => True
  WX_SUMMABLE_SCHATTEN_MAJORANT := fun _ => True
  fixedDenominatorClosure := by
    intro _ _ _
    trivial
  graphTensorClosure := by
    intro _ _ _
    trivial
  summableSchattenClosure := by
    intro _ _ _ _ _ _
    trivial

set_option linter.defProp false in
/-- Closed graph, blockwise, and summability inputs for the prebuild pair. -/
def strengthenedDyadicPrebuildPairInputs :
    StrengthenedPairWorkInputs strengthenedDyadicPrebuildInterface
      strengthenedPrebuildPair where
  WX_GRAPH_TRANSPORT_closed := True.intro
  WX_BLOCK_SCHATTEN_closed := by
    intro _
    trivial
  WX_SUMMABLE_SCHATTEN_MAJORANT_closed := True.intro

/-- Closed dyadic inputs for both entries of the prebuild registry. -/
theorem STRENGTHENED_DYADIC_PREBUILD_ALL_WORK_INPUTS :
    AllStrengthenedPairWorkInputs strengthenedDyadicPrebuildInterface
      strengthenedPrebuildRegistry := by
  change
    StrengthenedPairWorkInputs strengthenedDyadicPrebuildInterface
        strengthenedPrebuildPair ∧
      StrengthenedPairWorkInputs strengthenedDyadicPrebuildInterface
          strengthenedPrebuildPair ∧
        True
  exact
    ⟨strengthenedDyadicPrebuildPairInputs,
      ⟨strengthenedDyadicPrebuildPairInputs, True.intro⟩⟩

/-- The one-pair endpoint traverses the decomposed dyadic frontier. -/
theorem STRENGTHENED_DYADIC_PREBUILD_ONE_PAIR :
    strengthenedPrebuildStatements.primePairHardyLittlewood
      strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_DYADIC
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedDyadicPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildAdmission True.intro
    strengthenedDyadicPrebuildPairInputs

/-- The recursive finite-family endpoint traverses the dyadic frontier. -/
theorem STRENGTHENED_DYADIC_PREBUILD_FINITE_FAMILY :
    strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
      strengthenedPrebuildRegistry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_DYADIC
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedDyadicPrebuildInterface strengthenedPrebuildRegistry
    STRENGTHENED_PREBUILD_ALL_ADMISSIONS True.intro
    STRENGTHENED_DYADIC_PREBUILD_ALL_WORK_INPUTS

/-- The two-family comparison endpoint traverses both work-input packages. -/
theorem STRENGTHENED_DYADIC_PREBUILD_TWO_FAMILY :
    strengthenedPrebuildStatements.twoFamilyDensityRatio
      strengthenedPrebuildPair strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_DYADIC
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedDyadicPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildPair strengthenedPrebuildAdmission
    strengthenedPrebuildAdmission True.intro
    strengthenedDyadicPrebuildPairInputs
    strengthenedDyadicPrebuildPairInputs

end AttackOnHardyLittlewood
