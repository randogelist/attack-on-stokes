/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedLargeSieveEndpoint
import AttackOnHardyLittlewood.StrengthenedTypeIIFrontier

/-!
# Endpoints from the Type-II dispersion frontier

The only blockwise binary WX input at this layer is Type-II dispersion.  The
Vaughan decomposition, Type-I control, affine large sieve, kernel-energy,
Hilbert--Schmidt, Schatten, and Hardy--Littlewood closures are downstream.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the Type-II work packet. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_TYPE_II
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedTypeIIFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX : interface.downstream.AX_AHVRPNT)
    (hWork : StrengthenedTypeIIPairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_LARGE_SIEVE
    statements spine interface.downstream pair admission hAX
    (interface.pairWorkInputsToLargeSieve pair hAX hWork)

/-- Pointwise prime-pair closure for every registered Type-II packet. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_TYPE_II
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedTypeIIFrontierInterface statements)
    (hAX : interface.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedTypeIIPairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_LARGE_SIEVE
    statements spine interface.downstream hAX registry hAdmissions
    (interface.allLargeSieveWorkInputsOfTypeII hAX registry hWork)

/-- Finite-family closure from the Type-II dispersion frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_TYPE_II
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedTypeIIFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX : interface.downstream.AX_AHVRPNT)
    (hWork : AllStrengthenedTypeIIPairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_LARGE_SIEVE
    statements spine interface.downstream registry hAdmissions hAX
    (interface.allLargeSieveWorkInputsOfTypeII hAX registry hWork)

/-- Two-family density comparison from Type-II dispersion work packets. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_TYPE_II
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedTypeIIFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX : interface.downstream.AX_AHVRPNT)
    (hFirst : StrengthenedTypeIIPairWorkInputs interface first)
    (hSecond : StrengthenedTypeIIPairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_LARGE_SIEVE
    statements spine interface.downstream first second firstAdmission
    secondAdmission hAX
    (interface.pairWorkInputsToLargeSieve first hAX hFirst)
    (interface.pairWorkInputsToLargeSieve second hAX hSecond)

end AttackOnHardyLittlewood
