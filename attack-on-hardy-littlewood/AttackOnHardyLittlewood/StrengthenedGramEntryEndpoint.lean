/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedGramMatrixEndpoint
import AttackOnHardyLittlewood.StrengthenedGramEntryFrontier

/-!
# Endpoints from the entrywise Gram frontier

The only blockwise binary WX input at this layer is decay of each off-diagonal
Gram cell, together with a global row-summation margin.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the entrywise Gram work packet. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_GRAM_ENTRY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedGramEntryFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX : interface.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : StrengthenedGramEntryPairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_GRAM_MATRIX
    statements spine interface.downstream pair admission hAX
    (interface.pairWorkInputsToGramMatrix pair hAX hWork)

/-- Pointwise prime-pair closure for every registered entrywise Gram packet. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_GRAM_ENTRY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedGramEntryFrontierInterface statements)
    (hAX : interface.downstream.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedGramEntryPairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_GRAM_MATRIX
    statements spine interface.downstream hAX registry hAdmissions
    (interface.allGramMatrixWorkInputsOfGramEntry hAX registry hWork)

/-- Finite-family closure from the entrywise Gram frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_GRAM_ENTRY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedGramEntryFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX : interface.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : AllStrengthenedGramEntryPairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_GRAM_MATRIX
    statements spine interface.downstream registry hAdmissions hAX
    (interface.allGramMatrixWorkInputsOfGramEntry hAX registry hWork)

/-- Two-family density comparison from entrywise Gram work packets. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_GRAM_ENTRY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedGramEntryFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX : interface.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hFirst : StrengthenedGramEntryPairWorkInputs interface first)
    (hSecond : StrengthenedGramEntryPairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_GRAM_MATRIX
    statements spine interface.downstream first second firstAdmission
    secondAdmission hAX
    (interface.pairWorkInputsToGramMatrix first hAX hFirst)
    (interface.pairWorkInputsToGramMatrix second hAX hSecond)

end AttackOnHardyLittlewood
