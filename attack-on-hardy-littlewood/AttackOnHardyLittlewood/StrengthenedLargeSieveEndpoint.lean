/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedKernelEnergyEndpoint
import AttackOnHardyLittlewood.StrengthenedLargeSieveFrontier

/-!
# Endpoints from the affine large-sieve frontier

The pair-specific analytic WX input is now one affine large-sieve estimate per
dyadic block, together with a global decay margin.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the large-sieve work packet. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_LARGE_SIEVE
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedLargeSieveFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX : interface.AX_AHVRPNT)
    (hWork : StrengthenedLargeSievePairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_KERNEL_ENERGY
    statements spine interface.toKernelEnergyFrontierInterface pair admission
    hAX (interface.pairWorkInputsToKernelEnergy pair hAX hWork)

/-- Pointwise prime-pair closure for every registered large-sieve packet. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_LARGE_SIEVE
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedLargeSieveFrontierInterface statements)
    (hAX : interface.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedLargeSievePairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_KERNEL_ENERGY
    statements spine interface.toKernelEnergyFrontierInterface hAX registry
    hAdmissions
    (interface.allKernelEnergyWorkInputsOfLargeSieve hAX registry hWork)

/-- Finite-family closure from the affine large-sieve frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_LARGE_SIEVE
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedLargeSieveFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX : interface.AX_AHVRPNT)
    (hWork : AllStrengthenedLargeSievePairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_KERNEL_ENERGY
    statements spine interface.toKernelEnergyFrontierInterface registry
    hAdmissions hAX
    (interface.allKernelEnergyWorkInputsOfLargeSieve hAX registry hWork)

/-- Two-family density comparison from affine large-sieve work packets. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_LARGE_SIEVE
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedLargeSieveFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX : interface.AX_AHVRPNT)
    (hFirst : StrengthenedLargeSievePairWorkInputs interface first)
    (hSecond : StrengthenedLargeSievePairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_KERNEL_ENERGY
    statements spine interface.toKernelEnergyFrontierInterface first second
    firstAdmission secondAdmission hAX
    (interface.pairWorkInputsToKernelEnergy first hAX hFirst)
    (interface.pairWorkInputsToKernelEnergy second hAX hSecond)

end AttackOnHardyLittlewood
