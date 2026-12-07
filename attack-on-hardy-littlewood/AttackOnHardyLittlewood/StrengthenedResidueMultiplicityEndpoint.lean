/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedPhaseIncrementEndpoint
import AttackOnHardyLittlewood.StrengthenedResidueMultiplicityFrontier

/-!
# Endpoints from the residue-multiplicity frontier

The only bandwise binary WX input at this layer is modular residue
multiplicity, together with a global spacing margin.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the residue-multiplicity work packet. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_RESIDUE_MULTIPLICITY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedResidueMultiplicityFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : StrengthenedResidueMultiplicityPairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_PHASE_INCREMENT
    statements spine interface.downstream pair admission hAX
    (interface.pairWorkInputsToPhaseIncrement pair hAX hWork)

/-- Pointwise prime-pair closure for every registered modular packet. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_RESIDUE_MULTIPLICITY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedResidueMultiplicityFrontierInterface statements)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedResidueMultiplicityPairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_PHASE_INCREMENT
    statements spine interface.downstream hAX registry hAdmissions
    (interface.allPhaseIncrementWorkInputsOfResidueMultiplicity hAX registry hWork)

/-- Finite-family closure from the residue-multiplicity frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_RESIDUE_MULTIPLICITY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedResidueMultiplicityFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : AllStrengthenedResidueMultiplicityPairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_PHASE_INCREMENT
    statements spine interface.downstream registry hAdmissions hAX
    (interface.allPhaseIncrementWorkInputsOfResidueMultiplicity hAX registry hWork)

/-- Two-family density comparison from residue-multiplicity work packets. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_RESIDUE_MULTIPLICITY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedResidueMultiplicityFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hFirst : StrengthenedResidueMultiplicityPairWorkInputs interface first)
    (hSecond : StrengthenedResidueMultiplicityPairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_PHASE_INCREMENT
    statements spine interface.downstream first second firstAdmission
    secondAdmission hAX
    (interface.pairWorkInputsToPhaseIncrement first hAX hFirst)
    (interface.pairWorkInputsToPhaseIncrement second hAX hSecond)

end AttackOnHardyLittlewood
