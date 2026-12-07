/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedSchattenEndpoint
import AttackOnHardyLittlewood.StrengthenedHilbertSchmidtFrontier

/-!
# Endpoints from the Hilbert--Schmidt decay frontier

The only WX inputs at this layer are graph transport, one Hilbert--Schmidt
decay statement per block, and a global decay margin.  Rank, trace domination,
and tail summability are reconstructed by the interface.
-/

namespace AttackOnHardyLittlewood

/-- One primitive affine pair from the reduced Hilbert--Schmidt work packet. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_HILBERT_SCHMIDT
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedHilbertSchmidtFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX : interface.AX_AHVRPNT)
    (hWork : StrengthenedHilbertSchmidtPairWorkInputs interface pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR_FROM_SCHATTEN
    statements spine interface.toSchattenFrontierInterface pair admission hAX
    (interface.pairWorkInputsToSchatten pair hAX hWork)

/-- Pointwise prime-pair closure for every pair in a registered finite list. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_HILBERT_SCHMIDT
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedHilbertSchmidtFrontierInterface statements)
    (hAX : interface.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      AllStrengthenedHilbertSchmidtPairWorkInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry hAdmissions hWork
  exact AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS_FROM_SCHATTEN
    statements spine interface.toSchattenFrontierInterface hAX registry
    hAdmissions
    (interface.allSchattenWorkInputsOfHilbertSchmidt hAX registry hWork)

/-- Finite-family closure from the reduced Hilbert--Schmidt frontier. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_HILBERT_SCHMIDT
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedHilbertSchmidtFrontierInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX : interface.AX_AHVRPNT)
    (hWork :
      AllStrengthenedHilbertSchmidtPairWorkInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY_FROM_SCHATTEN
    statements spine interface.toSchattenFrontierInterface registry
    hAdmissions hAX
    (interface.allSchattenWorkInputsOfHilbertSchmidt hAX registry hWork)

/-- Two-family density comparison from reduced Hilbert--Schmidt work packets. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_HILBERT_SCHMIDT
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedHilbertSchmidtFrontierInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX : interface.AX_AHVRPNT)
    (hFirst : StrengthenedHilbertSchmidtPairWorkInputs interface first)
    (hSecond : StrengthenedHilbertSchmidtPairWorkInputs interface second) :
    statements.twoFamilyDensityRatio first second :=
  AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO_FROM_SCHATTEN
    statements spine interface.toSchattenFrontierInterface first second
    firstAdmission secondAdmission hAX
    (interface.pairWorkInputsToSchatten first hAX hFirst)
    (interface.pairWorkInputsToSchatten second hAX hSecond)

end AttackOnHardyLittlewood
