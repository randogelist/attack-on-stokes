/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedBilinearOperatorEndpoint
import AttackOnHardyLittlewood.StrengthenedGramMatrixFrontier

/-!
# Endpoints from the Gram-matrix frontier

The only blockwise binary WX input at this layer is off-diagonal Gram decay.
Diagonal and Schur control are reconstructed theoremically.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the Gram-decay work packet. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_GRAM_MATRIX
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedGramMatrixFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX : interface.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : StrengthenedGramMatrixPairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_BILINEAR_OPERATOR
    statements spine interface.downstream pair admission hAX
    (interface.pairWorkInputsToBilinearOperator pair hAX hWork)

/-- Pointwise prime-pair closure for every registered Gram packet. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_GRAM_MATRIX
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedGramMatrixFrontierInterface statements)
    (hAX : interface.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedGramMatrixPairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_BILINEAR_OPERATOR
    statements spine interface.downstream hAX registry hAdmissions
    (interface.allBilinearOperatorWorkInputsOfGramMatrix hAX registry hWork)

/-- Finite-family closure from the Gram-matrix frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_GRAM_MATRIX
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedGramMatrixFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX : interface.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : AllStrengthenedGramMatrixPairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_BILINEAR_OPERATOR
    statements spine interface.downstream registry hAdmissions hAX
    (interface.allBilinearOperatorWorkInputsOfGramMatrix hAX registry hWork)

/-- Two-family density comparison from Gram-decay work packets. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_GRAM_MATRIX
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedGramMatrixFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX : interface.downstream.downstream.downstream.AX_AHVRPNT)
    (hFirst : StrengthenedGramMatrixPairWorkInputs interface first)
    (hSecond : StrengthenedGramMatrixPairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_BILINEAR_OPERATOR
    statements spine interface.downstream first second firstAdmission
    secondAdmission hAX
    (interface.pairWorkInputsToBilinearOperator first hAX hFirst)
    (interface.pairWorkInputsToBilinearOperator second hAX hSecond)

end AttackOnHardyLittlewood
