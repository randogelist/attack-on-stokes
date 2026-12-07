/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedGramEntryEndpoint
import AttackOnHardyLittlewood.StrengthenedOscillatoryCellFrontier

/-!
# Endpoints from the oscillatory-cell frontier

The only cellwise binary WX input at this layer is normalized oscillatory-sum
cancellation, together with a global decay margin.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the oscillatory-cell work packet. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_OSCILLATORY_CELL
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedOscillatoryCellFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : StrengthenedOscillatoryCellPairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_GRAM_ENTRY
    statements spine interface.downstream pair admission hAX
    (interface.pairWorkInputsToGramEntry pair hAX hWork)

/-- Pointwise prime-pair closure for every registered oscillatory packet. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_OSCILLATORY_CELL
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedOscillatoryCellFrontierInterface statements)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedOscillatoryCellPairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_GRAM_ENTRY
    statements spine interface.downstream hAX registry hAdmissions
    (interface.allGramEntryWorkInputsOfOscillatoryCell hAX registry hWork)

/-- Finite-family closure from the oscillatory-cell frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_OSCILLATORY_CELL
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedOscillatoryCellFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : AllStrengthenedOscillatoryCellPairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_GRAM_ENTRY
    statements spine interface.downstream registry hAdmissions hAX
    (interface.allGramEntryWorkInputsOfOscillatoryCell hAX registry hWork)

/-- Two-family density comparison from oscillatory-cell work packets. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_OSCILLATORY_CELL
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedOscillatoryCellFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hFirst : StrengthenedOscillatoryCellPairWorkInputs interface first)
    (hSecond : StrengthenedOscillatoryCellPairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_GRAM_ENTRY
    statements spine interface.downstream first second firstAdmission
    secondAdmission hAX
    (interface.pairWorkInputsToGramEntry first hAX hFirst)
    (interface.pairWorkInputsToGramEntry second hAX hSecond)

end AttackOnHardyLittlewood
