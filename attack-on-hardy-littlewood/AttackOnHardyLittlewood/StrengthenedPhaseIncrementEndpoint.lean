/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedDifferencedCellEndpoint
import AttackOnHardyLittlewood.StrengthenedPhaseIncrementFrontier

/-!
# Endpoints from the phase-increment resonance frontier

The only bandwise binary WX input at this layer is a resonance-count estimate
for each phase band, together with a global phase-increment decay margin.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the phase-resonance work packet. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_PHASE_INCREMENT
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedPhaseIncrementFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : StrengthenedPhaseIncrementPairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_DIFFERENCED_CELL
    statements spine interface.downstream pair admission hAX
    (interface.pairWorkInputsToDifferencedCell pair hAX hWork)

/-- Pointwise prime-pair closure for every registered phase-resonance packet. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_PHASE_INCREMENT
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedPhaseIncrementFrontierInterface statements)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedPhaseIncrementPairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_DIFFERENCED_CELL
    statements spine interface.downstream hAX registry hAdmissions
    (interface.allDifferencedCellWorkInputsOfPhaseIncrement hAX registry hWork)

/-- Finite-family closure from the phase-resonance frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_PHASE_INCREMENT
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedPhaseIncrementFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : AllStrengthenedPhaseIncrementPairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_DIFFERENCED_CELL
    statements spine interface.downstream registry hAdmissions hAX
    (interface.allDifferencedCellWorkInputsOfPhaseIncrement hAX registry hWork)

/-- Two-family density comparison from phase-resonance work packets. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_PHASE_INCREMENT
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedPhaseIncrementFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hFirst : StrengthenedPhaseIncrementPairWorkInputs interface first)
    (hSecond : StrengthenedPhaseIncrementPairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_DIFFERENCED_CELL
    statements spine interface.downstream first second firstAdmission
    secondAdmission hAX
    (interface.pairWorkInputsToDifferencedCell first hAX hFirst)
    (interface.pairWorkInputsToDifferencedCell second hAX hSecond)

end AttackOnHardyLittlewood
