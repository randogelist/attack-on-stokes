/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedEndpoint
import AttackOnHardyLittlewood.StrengthenedDyadicFrontier

/-!
# Endpoints from the decomposed dyadic frontier

These declarations expose the exact AX/WX boundary.  The accepted one-point
input is `AX_AHVRPNT`.  The graph transport, every blockwise Schatten estimate,
and the summable majorant remain independent work inputs.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the decomposed dyadic frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_DYADIC
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedDyadicFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX : interface.AX_AHVRPNT)
    (hWork : StrengthenedPairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR
    statements spine interface.toStrengthenedAHVRInterface pair admission
    hAX hWork

/-- Pointwise prime-pair closure for every pair in a registered finite list. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_DYADIC
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedDyadicFrontierInterface statements)
    (hAX : interface.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedPairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS
    statements spine interface.toStrengthenedAHVRInterface hAX registry
    hAdmissions
    (interface.allTwoPointInputsOfDyadic registry hWork)

/-- Finite-family closure from the decomposed dyadic frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_DYADIC
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedDyadicFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX : interface.AX_AHVRPNT)
    (hWork : AllStrengthenedPairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY
    statements spine interface.toStrengthenedAHVRInterface registry
    hAdmissions hAX
    (interface.allTwoPointInputsOfDyadic registry hWork)

/-- Two-family density comparison with each work obligation visible. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_DYADIC
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedDyadicFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX : interface.AX_AHVRPNT)
    (hFirst : StrengthenedPairWorkInputs interface first)
    (hSecond : StrengthenedPairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO
    statements spine interface.toStrengthenedAHVRInterface first second
    firstAdmission secondAdmission hAX hFirst hSecond

end AttackOnHardyLittlewood
