/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedSpine

/-!
# Strengthened affine Hardy--Littlewood endpoints

These declarations compose the full B-Tier ladder.  The only nonroutine inputs
are exposed by `StrengthenedAHVRInterface`: one-point AHVRPNT, a pair-specific
two-point input, graph transport, and summable Schatten decay.
-/

namespace AttackOnHardyLittlewood

/--
One primitive admissible affine pair from AHVRPNT and the explicit two-point
provider.  Every intermediate stage is named in the proof term.
-/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedAHVRInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAHVRPNT : interface.ahvrpnt)
    (hTwoPoint : interface.twoPointInput pair) :
    statements.primePairHardyLittlewood pair := by
  have hEligible : StrengthenedStatements.Eligible statements pair :=
    ⟨admission.primitive, admission.admissible⟩
  have hLocal := spine.localFactorsOfEligible pair hEligible
  have hSingular := spine.singularSeriesOfLocalFactors pair hLocal
  have hFinite := spine.finiteLocalModelOfSingularSeries pair hSingular
  have hCentered := spine.centeredDecompositionOfFiniteModel pair hFinite
  have hCharacters := spine.rationalCharacterBridgeOfCentered pair hCentered
  have hFixed :=
    interface.fixedDenominatorClosure pair hAHVRPNT hCharacters
  have hGraph :=
    interface.graphTensorClosure pair hAHVRPNT hTwoPoint
  have hSchatten :=
    interface.schattenClosure pair hAHVRPNT hTwoPoint hGraph
  have hDyadic := spine.dyadicDecayOfSchatten pair hGraph hSchatten
  have hTail := spine.denominatorTailOfDyadic pair hDyadic
  have hResidual :=
    spine.residualMixingOfTail pair hFinite hCentered hCharacters hFixed hTail
  have hSmooth :=
    spine.smoothHardyLittlewoodOfResidual pair hSingular hResidual
  have hSharp := spine.sharpWeightedOfSmooth pair hSmooth
  have hPrimePowers :=
    spine.primePowersNegligibleOfEligible pair hEligible
  exact spine.primePairOfWeighted pair hPrimePowers hSharp

/-- Pointwise affine Hardy--Littlewood for every member of a finite registry. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedAHVRInterface statements)
    (hAHVRPNT : interface.ahvrpnt) :
    ∀ registry,
      AllPairAdmissions statements registry →
      StrengthenedAHVRInterface.AllTwoPointInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry
  induction registry with
  | nil =>
      intro _ _
      trivial
  | cons pair rest ih =>
      intro hAdmissions hTwoPoint
      change
        PairAdmission statements pair ∧
          AllPairAdmissions statements rest at hAdmissions
      change
        interface.twoPointInput pair ∧
          StrengthenedAHVRInterface.AllTwoPointInputs interface rest at hTwoPoint
      change
        statements.primePairHardyLittlewood pair ∧
          StrengthenedStatements.AllPrimePairs statements rest
      constructor
      · exact
          AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR
            statements spine interface pair hAdmissions.1 hAHVRPNT hTwoPoint.1
      · exact ih hAdmissions.2 hTwoPoint.2

/-- Finite-family Hardy--Littlewood from the pointwise registered closures. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedAHVRInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAHVRPNT : interface.ahvrpnt)
    (hTwoPoint :
      StrengthenedAHVRInterface.AllTwoPointInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  spine.finiteFamilyOfPointwise registry
    (AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS
      statements spine interface hAHVRPNT registry hAdmissions hTwoPoint)

/-- Direct density comparison for two admitted affine progression families. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedAHVRInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAHVRPNT : interface.ahvrpnt)
    (hFirst : interface.twoPointInput first)
    (hSecond : interface.twoPointInput second) :
    statements.twoFamilyDensityRatio first second :=
  spine.twoFamilyRatioOfPointwise first second
    (AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR
      statements spine interface first firstAdmission hAHVRPNT hFirst)
    (AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR
      statements spine interface second secondAdmission hAHVRPNT hSecond)

end AttackOnHardyLittlewood
