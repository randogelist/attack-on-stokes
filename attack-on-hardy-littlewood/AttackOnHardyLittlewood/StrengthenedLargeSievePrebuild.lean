/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedPrebuild
import AttackOnHardyLittlewood.StrengthenedLargeSieveEndpoint

/-!
# Closed prebuild for the affine large-sieve frontier

Every AX and WX proposition is instantiated by `True`.  This validates only
the dependency wiring and makes no large-sieve or Hardy--Littlewood claim.
-/

namespace AttackOnHardyLittlewood

set_option linter.defProp false in
/-- Tautological large-sieve frontier used only by the work check. -/
def strengthenedLargeSievePrebuildInterface :
    StrengthenedLargeSieveFrontierInterface
      strengthenedPrebuildStatements where
  AX_AHVRPNT := True
  WX_GRAPH_TRANSPORT := fun _ => True
  WX_BLOCK_AFFINE_LARGE_SIEVE := fun _ _ => True
  WX_LARGE_SIEVE_DECAY_MARGIN := fun _ => True
  blockKernelRealization := fun _ _ => True
  blockSpectralExpansion := fun _ _ => True
  blockFrequencyPacking := fun _ _ => True
  blockOffDiagonalEnergyDecay := fun _ _ => True
  offDiagonalDecayMargin := fun _ => True
  blockDiagonalEnergyControl := fun _ _ => True
  blockHilbertSchmidtDecay := fun _ _ => True
  hilbertSchmidtDecayMargin := fun _ => True
  blockRankControl := fun _ _ => True
  blockTraceDomination := fun _ _ => True
  tailSummability := fun _ => True
  fixedDenominatorClosure := by
    intro _ _ _
    trivial
  graphTensorClosure := by
    intro _ _ _
    trivial
  kernelRealizationClosure := by
    intro _ _ _ _
    trivial
  spectralExpansionClosure := by
    intro _ _ _ _
    trivial
  frequencyPackingClosure := by
    intro _ _ _ _
    trivial
  offDiagonalEnergyClosure := by
    intro _ _ _ _ _
    trivial
  offDiagonalMarginClosure := by
    intro _ _ _
    trivial
  diagonalEnergyClosure := by
    intro _ _ _ _
    trivial
  hilbertSchmidtDecayClosure := by
    intro _ _ _ _ _
    trivial
  decayMarginClosure := by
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
/-- Closed graph, blockwise large-sieve, and margin inputs. -/
def strengthenedLargeSievePrebuildPairInputs :
    StrengthenedLargeSievePairWorkInputs
      strengthenedLargeSievePrebuildInterface strengthenedPrebuildPair where
  WX_GRAPH_TRANSPORT_closed := True.intro
  WX_BLOCK_AFFINE_LARGE_SIEVE_closed := by
    intro _
    trivial
  WX_LARGE_SIEVE_DECAY_MARGIN_closed := True.intro

/-- Closed large-sieve inputs for both entries of the prebuild registry. -/
theorem STRENGTHENED_LARGE_SIEVE_PREBUILD_ALL_WORK_INPUTS :
    AllStrengthenedLargeSievePairWorkInputs
      strengthenedLargeSievePrebuildInterface
      strengthenedPrebuildRegistry := by
  change
    StrengthenedLargeSievePairWorkInputs
        strengthenedLargeSievePrebuildInterface strengthenedPrebuildPair ∧
      StrengthenedLargeSievePairWorkInputs
          strengthenedLargeSievePrebuildInterface strengthenedPrebuildPair ∧
        True
  exact
    ⟨strengthenedLargeSievePrebuildPairInputs,
      ⟨strengthenedLargeSievePrebuildPairInputs, True.intro⟩⟩

/-- The one-pair endpoint traverses the affine large-sieve frontier. -/
theorem STRENGTHENED_LARGE_SIEVE_PREBUILD_ONE_PAIR :
    strengthenedPrebuildStatements.primePairHardyLittlewood
      strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_LARGE_SIEVE
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedLargeSievePrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildAdmission True.intro
    strengthenedLargeSievePrebuildPairInputs

/-- The finite-family endpoint traverses the affine large-sieve frontier. -/
theorem STRENGTHENED_LARGE_SIEVE_PREBUILD_FINITE_FAMILY :
    strengthenedPrebuildStatements.finiteFamilyHardyLittlewood
      strengthenedPrebuildRegistry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_LARGE_SIEVE
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedLargeSievePrebuildInterface strengthenedPrebuildRegistry
    STRENGTHENED_PREBUILD_ALL_ADMISSIONS True.intro
    STRENGTHENED_LARGE_SIEVE_PREBUILD_ALL_WORK_INPUTS

/-- The two-family endpoint traverses both large-sieve packets. -/
theorem STRENGTHENED_LARGE_SIEVE_PREBUILD_TWO_FAMILY :
    strengthenedPrebuildStatements.twoFamilyDensityRatio
      strengthenedPrebuildPair strengthenedPrebuildPair :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_LARGE_SIEVE
    strengthenedPrebuildStatements strengthenedPrebuildSpine
    strengthenedLargeSievePrebuildInterface strengthenedPrebuildPair
    strengthenedPrebuildPair strengthenedPrebuildAdmission
    strengthenedPrebuildAdmission True.intro
    strengthenedLargeSievePrebuildPairInputs
    strengthenedLargeSievePrebuildPairInputs

end AttackOnHardyLittlewood
