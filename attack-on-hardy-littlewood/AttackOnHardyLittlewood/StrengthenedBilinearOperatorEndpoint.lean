/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedTypeIIEndpoint
import AttackOnHardyLittlewood.StrengthenedBilinearOperatorFrontier

/-!
# Endpoints from the normalized bilinear-operator frontier

The binary block input is now an operator-decay estimate after theoremic
kernel realization and coefficient normalization.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the normalized bilinear work packet. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_BILINEAR_OPERATOR
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedBilinearOperatorFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX : interface.downstream.downstream.AX_AHVRPNT)
    (hWork : StrengthenedBilinearOperatorPairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_TYPE_II
    statements spine interface.downstream pair admission hAX
    (interface.pairWorkInputsToTypeII pair hAX hWork)

/-- Pointwise prime-pair closure for every registered bilinear packet. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_BILINEAR_OPERATOR
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedBilinearOperatorFrontierInterface statements)
    (hAX : interface.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedBilinearOperatorPairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_TYPE_II
    statements spine interface.downstream hAX registry hAdmissions
    (interface.allTypeIIWorkInputsOfBilinearOperator hAX registry hWork)

/-- Finite-family closure from the normalized bilinear frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_BILINEAR_OPERATOR
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedBilinearOperatorFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX : interface.downstream.downstream.AX_AHVRPNT)
    (hWork :
      AllStrengthenedBilinearOperatorPairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_TYPE_II
    statements spine interface.downstream registry hAdmissions hAX
    (interface.allTypeIIWorkInputsOfBilinearOperator hAX registry hWork)

/-- Two-family density comparison from normalized bilinear work packets. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_BILINEAR_OPERATOR
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedBilinearOperatorFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX : interface.downstream.downstream.AX_AHVRPNT)
    (hFirst : StrengthenedBilinearOperatorPairWorkInputs interface first)
    (hSecond : StrengthenedBilinearOperatorPairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_TYPE_II
    statements spine interface.downstream first second firstAdmission
    secondAdmission hAX
    (interface.pairWorkInputsToTypeII first hAX hFirst)
    (interface.pairWorkInputsToTypeII second hAX hSecond)

end AttackOnHardyLittlewood
