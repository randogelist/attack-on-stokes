/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedPrebuild
import AttackOnHardyLittlewood.StrengthenedHilbertSchmidtEndpoint

/-!
# Closed prebuild for the Hilbert--Schmidt decay frontier

Every AX and WX proposition is instantiated by `True`.  The module validates
only the reduced dependency wiring and makes no analytic or arithmetic claim.
-/

namespace AttackOnHardyLittlewood

set_option linter.defProp false in
/-- Tautological Hilbert--Schmidt frontier used only by the work check. -/
def strengthenedHilbertSchmidtPrebuildInterface :
    StrengthenedHilbertSchmidtFrontierInterface
      strengthenedPrebuildStatements where
  AX_AHVRPNT := True
  WX_GRAPH_TRANSPORT := fun _ => True
  WX_BLOCK_HILBERT_SCHMIDT_DECAY := fun _ _ => True
  WX_DECAY_MARGIN := fun _ => True
  blockRankControl := fun _ _ => True
  blockTraceDomination := fun _ _ => True
  tailSummability := fun _ => True
  fixedDenominatorClosure := by
    intro _ _ _
    trivial
  graphTensorClosure := by
    intro _ _ _
    trivial
  rankControlClosure := by
    intro _ _ _
    trivial
  traceDominationClosure := by
    intro _ _ _ _
    trivial
  tailSummabilityClosure := by
    intro _ _ _ _ _
    trivial
  summableSchattenClosure := by
    intro _ _ _ _ _ _ _ _
    trivial

set_option linter.defProp false in
/-- Closed graph, blockwise Hilbert--Schmidt, and margin inputs. -/
def strengthenedHilbertSchmidtPrebuildPairInputs :
    StrengthenedHilbertSchmidtPairWorkInputs
      strengthenedHilbertSchmidtPrebuildInterface strengthenedPrebuildPair where
  WX_GRAPH_TRANSPORT_closed := True.intro
  WX_BLOCK_HILBERT_SCHMIDT_DECAY_closed := by
    intro _
    trivial
  WX_DECAY_MARGIN_closed := True.intro

/-- Closed reduced inputs for both entries of the prebuild registry. -/
theorem STRENGTHENED_HILBERT_SCHMIDT_PREBUILD_ALL_WORK_INPUTS :
    AllStrengthenedHilbertSchmidtPairWorkInputs
      strengthenedHilbertSchmidtPrebuildInterface
      strengthenedPrebuildRegistry := by
  change
    StrengthenedHilbertSchmidtPairWorkInputs
        strengthenedHilbertSchmidtPrebuildInterface strengthenedPrebuildPair ∧
      StrengthenedHilbertSchmidtPairWorkInputs
          strengthenedHilbertSchmidtPrebuildInterface strengthenedPrebuildPair ∧
        True
  exact
    ⟨strengthenedHilbertSchmidtPrebuildPairInputs,
      ⟨strengthenedHilbertSchmidtPrebuildPairInputs, True.intro⟩⟩

/-- The one-pair endpoint traverses the reduced frontier. -/
theorem STRENGTHENED_HILBERT_SCHMIDT_PREBUILD_ONE_PAIR :
    strengthenedPrebuildStatements.primePairHardyLittlewood
      strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_HILBERT_SCHMIDT
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedHilbertSchmidtPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildAdmission True.intro
    strengthenedHilbertSchmidtPrebuildPairInputs

/-- The finite-family endpoint traverses the reduced frontier. -/
theorem STRENGTHENED_HILBERT_SCHMIDT_PREBUILD_FINITE_FAMILY :
    strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
      strengthenedPrebuildRegistry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_HILBERT_SCHMIDT
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedHilbertSchmidtPrebuildInterface strengthenedPrebuildRegistry
    STRENGTHENED_PREBUILD_ALL_ADMISSIONS True.intro
    STRENGTHENED_HILBERT_SCHMIDT_PREBUILD_ALL_WORK_INPUTS

/-- The two-family endpoint traverses both reduced work packets. -/
theorem STRENGTHENED_HILBERT_SCHMIDT_PREBUILD_TWO_FAMILY :
    strengthenedPrebuildStatements.twoFamilyDensityRatio
      strengthenedPrebuildPair strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_HILBERT_SCHMIDT
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedHilbertSchmidtPrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildPair strengthenedPrebuildAdmission
    strengthenedPrebuildAdmission True.intro
    strengthenedHilbertSchmidtPrebuildPairInputs
    strengthenedHilbertSchmidtPrebuildPairInputs

end AttackOnHardyLittlewood
