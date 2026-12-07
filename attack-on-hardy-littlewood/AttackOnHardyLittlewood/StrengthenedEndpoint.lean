/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedSpine

/-!
# Strengthened affine Hardy--Littlewood endpoints

The accepted one-point input is `AX_AHVRPNT`; the pair-specific unresolved
second-order input is `WX_TWO_POINT_INPUT`.
-/

namespace AttackOnHardyLittlewood

/-- One primitive admissible affine pair from AX_AHVRPNT and the explicit WX input. -/
theorem AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedAHVRInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX_AHVRPNT : interface.AX_AHVRPNT)
    (hWX_TWO_POINT_INPUT : interface.WX_TWO_POINT_INPUT pair) :
    statements.primePairHardyLittlewood pair := by
  have hEligible : StrengthenedStatements.Eligible statements pair :=
    ⟨admission.primitive, admission.admissible⟩
  have hLocal := spine.localFactorsOfEligible pair hEligible
  have hSingular := spine.singularSeriesOfLocalFactors pair hLocal
  have hFinite := spine.finiteLocalModelOfSingularSeries pair hSingular
  have hCentered := spine.centeredDecompositionOfFiniteModel pair hFinite
  have hCharacters := spine.rationalCharacterBridgeOfCentered pair hCentered
  have hFixed :=
    interface.fixedDenominatorClosure pair hAX_AHVRPNT hCharacters
  have hGraph :=
    interface.graphTensorClosure pair hAX_AHVRPNT hWX_TWO_POINT_INPUT
  have hSchatten :=
    interface.schattenClosure pair hAX_AHVRPNT hWX_TWO_POINT_INPUT hGraph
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

/-- Canonical AX/WX name for the one-pair conditional closure. -/
theorem AX_AHVRPNT_WX_TWO_POINT_TO_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedAHVRInterface statements)
    (pair : PrimitiveAffinePair)
    (admission : PairAdmission statements pair)
    (hAX_AHVRPNT : interface.AX_AHVRPNT)
    (hWX_TWO_POINT_INPUT : interface.WX_TWO_POINT_INPUT pair) :
    statements.primePairHardyLittlewood pair :=
  AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR statements spine interface pair
    admission hAX_AHVRPNT hWX_TWO_POINT_INPUT

/-- Pointwise affine Hardy--Littlewood for every member of a finite registry. -/
theorem AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedAHVRInterface statements)
    (hAX_AHVRPNT : interface.AX_AHVRPNT) :
    ∀ registry,
      AllPairAdmissions statements registry →
      StrengthenedAHVRInterface.AllWXTwoPointInputs interface registry →
      StrengthenedStatements.AllPrimePairs statements registry := by
  intro registry
  induction registry with
  | nil =>
      intro _ _
      trivial
  | cons pair rest ih =>
      intro hAdmissions hWXInputs
      change
        PairAdmission statements pair ∧
          AllPairAdmissions statements rest at hAdmissions
      change
        interface.WX_TWO_POINT_INPUT pair ∧
          StrengthenedAHVRInterface.AllWXTwoPointInputs interface rest at hWXInputs
      change
        statements.primePairHardyLittlewood pair ∧
          StrengthenedStatements.AllPrimePairs statements rest
      constructor
      · exact
          AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR
            statements spine interface pair hAdmissions.1 hAX_AHVRPNT hWXInputs.1
      · exact ih hAdmissions.2 hWXInputs.2

/-- Finite-family Hardy--Littlewood from the pointwise registered closures. -/
theorem AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedAHVRInterface statements)
    (registry : List PrimitiveAffinePair)
    (hAdmissions : AllPairAdmissions statements registry)
    (hAX_AHVRPNT : interface.AX_AHVRPNT)
    (hWXInputs :
      StrengthenedAHVRInterface.AllWXTwoPointInputs interface registry) :
    statements.finiteFamilyHardyLittlewood registry :=
  spine.finiteFamilyOfPointwise registry
    (AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS
      statements spine interface hAX_AHVRPNT registry hAdmissions hWXInputs)

/-- Direct density comparison for two admitted affine progression families. -/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO
    (statements : StrengthenedStatements)
    (spine : StrengthenedBridgeSpine statements)
    (interface : StrengthenedAHVRInterface statements)
    (first second : PrimitiveAffinePair)
    (firstAdmission : PairAdmission statements first)
    (secondAdmission : PairAdmission statements second)
    (hAX_AHVRPNT : interface.AX_AHVRPNT)
    (hWX_FIRST : interface.WX_TWO_POINT_INPUT first)
    (hWX_SECOND : interface.WX_TWO_POINT_INPUT second) :
    statements.twoFamilyDensityRatio first second :=
  spine.twoFamilyRatioOfPointwise first second
    (AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR
      statements spine interface first firstAdmission hAX_AHVRPNT hWX_FIRST)
    (AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR
      statements spine interface second secondAdmission hAX_AHVRPNT hWX_SECOND)

end AttackOnHardyLittlewood
