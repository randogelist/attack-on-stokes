/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedDyadicEndpoint
import AttackOnHardyLittlewood.StrengthenedSchattenFrontier

/-!
# Endpoints from the quantitative Schatten frontier

These declarations expose graph transport, rank control, Hilbert--Schmidt
control, trace domination, and tail summability as separate WX obligations.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the lower-level Schatten work packet. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_SCHATTEN
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedSchattenFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX : interface.AX_AHVRPNT)
    (hWork : StrengthenedSchattenPairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_DYADIC
    statements spine interface.toDyadicFrontierInterface pair admission hAX
    (interface.pairWorkInputsToDyadic pair hWork)

/-- Pointwise prime-pair closure for every pair in a registered finite list. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_SCHATTEN
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedSchattenFrontierInterface statements)
    (hAX : interface.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedSchattenPairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_DYADIC
    statements spine interface.toDyadicFrontierInterface hAX registry
    hAdmissions
    (interface.allDyadicWorkInputsOfSchatten registry hWork)

/-- Finite-family closure from the lower-level Schatten frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_SCHATTEN
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedSchattenFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX : interface.AX_AHVRPNT)
    (hWork : AllStrengthenedSchattenPairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_DYADIC
    statements spine interface.toDyadicFrontierInterface registry
    hAdmissions hAX
    (interface.allDyadicWorkInputsOfSchatten registry hWork)

/-- Two-family density comparison with all block-level obligations visible. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_SCHATTEN
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedSchattenFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX : interface.AX_AHVRPNT)
    (hFirst : StrengthenedSchattenPairWorkInputs interface first)
    (hSecond : StrengthenedSchattenPairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_DYADIC
    statements spine interface.toDyadicFrontierInterface first second
    firstAdmission secondAdmission hAX
    (interface.pairWorkInputsToDyadic first hFirst)
    (interface.pairWorkInputsToDyadic second hSecond)

end AttackOnHardyLittlewood
