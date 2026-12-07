/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedOscillatoryCellEndpoint
import AttackOnHardyLittlewood.StrengthenedDifferencedCellFrontier

/-!
# Endpoints from the differenced-cell frontier

The only shiftwise binary WX input at this layer is decay of each positive
shifted correlation, together with a global differencing margin.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the shifted-correlation work packet. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_DIFFERENCED_CELL
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedDifferencedCellFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : StrengthenedDifferencedCellPairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_OSCILLATORY_CELL
    statements spine interface.downstream pair admission hAX
    (interface.pairWorkInputsToOscillatoryCell pair hAX hWork)

/-- Pointwise prime-pair closure for every registered shifted packet. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_DIFFERENCED_CELL
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedDifferencedCellFrontierInterface statements)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedDifferencedCellPairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_OSCILLATORY_CELL
    statements spine interface.downstream hAX registry hAdmissions
    (interface.allOscillatoryCellWorkInputsOfDifferencedCell hAX registry hWork)

/-- Finite-family closure from the shifted-correlation frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_DIFFERENCED_CELL
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedDifferencedCellFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : AllStrengthenedDifferencedCellPairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_OSCILLATORY_CELL
    statements spine interface.downstream registry hAdmissions hAX
    (interface.allOscillatoryCellWorkInputsOfDifferencedCell hAX registry hWork)

/-- Two-family density comparison from shifted-correlation work packets. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_DIFFERENCED_CELL
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedDifferencedCellFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hFirst : StrengthenedDifferencedCellPairWorkInputs interface first)
    (hSecond : StrengthenedDifferencedCellPairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_OSCILLATORY_CELL
    statements spine interface.downstream first second firstAdmission
    secondAdmission hAX
    (interface.pairWorkInputsToOscillatoryCell first hAX hFirst)
    (interface.pairWorkInputsToOscillatoryCell second hAX hSecond)

end AttackOnHardyLittlewood
