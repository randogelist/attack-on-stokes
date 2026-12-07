/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedResidueMultiplicityEndpoint
import AttackOnHardyLittlewood.StrengthenedCongruenceFiberFrontier

/-!
# Endpoints from the congruence-fiber frontier

The local WX input now identifies each phase-resonance condition with an
explicit affine congruence.  Gcd classification, exact complete-fiber size,
and residue-window intersection are theoremic downstream stages.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the congruence-fiber work packet. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_CONGRUENCE_FIBER
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedCongruenceFiberFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : StrengthenedCongruenceFiberPairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_RESIDUE_MULTIPLICITY
    statements spine interface.downstream pair admission hAX
    (interface.pairWorkInputsToResidueMultiplicity pair hAX hWork)

/-- Pointwise prime-pair closure for every registered congruence packet. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_CONGRUENCE_FIBER
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedCongruenceFiberFrontierInterface statements)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedCongruenceFiberPairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_RESIDUE_MULTIPLICITY
    statements spine interface.downstream hAX registry hAdmissions
    (interface.allResidueMultiplicityWorkInputsOfCongruenceFiber hAX registry hWork)

/-- Finite-family closure from the congruence-fiber frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_CONGRUENCE_FIBER
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedCongruenceFiberFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hWork : AllStrengthenedCongruenceFiberPairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_RESIDUE_MULTIPLICITY
    statements spine interface.downstream registry hAdmissions hAX
    (interface.allResidueMultiplicityWorkInputsOfCongruenceFiber hAX registry hWork)

/-- Two-family density comparison from congruence-fiber work packets. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_CONGRUENCE_FIBER
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedCongruenceFiberFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (hFirst : StrengthenedCongruenceFiberPairWorkInputs interface first)
    (hSecond : StrengthenedCongruenceFiberPairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_RESIDUE_MULTIPLICITY
    statements spine interface.downstream first second firstAdmission
    secondAdmission hAX
    (interface.pairWorkInputsToResidueMultiplicity first hAX hFirst)
    (interface.pairWorkInputsToResidueMultiplicity second hAX hSecond)

end AttackOnHardyLittlewood
