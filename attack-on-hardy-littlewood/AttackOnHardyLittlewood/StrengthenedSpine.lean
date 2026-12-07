/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.AffinePair

/-!
# Strengthened affine Hardy--Littlewood spine

The contract separates finite arithmetic, one-point character reconstruction,
affine graph-tensor realization, summable Schatten decay, and downstream
Hardy--Littlewood closures. Accepted inputs are named `AX_*`; unresolved
work-required inputs are named `WX_*`.
-/

namespace AttackOnHardyLittlewood

/-- Named propositions at every stage of the strengthened B-Tier spine. -/
structure StrengthenedStatements where
  primitive : PrimitiveAffinePair → Prop
  admissible : PrimitiveAffinePair → Prop
  localFactors : PrimitiveAffinePair → Prop
  singularSeriesIdentified : PrimitiveAffinePair → Prop
  finiteLocalModel : PrimitiveAffinePair → Prop
  centeredDecomposition : PrimitiveAffinePair → Prop
  rationalCharacterBridge : PrimitiveAffinePair → Prop
  fixedDenominatorControl : PrimitiveAffinePair → Prop
  graphTensorRealization : PrimitiveAffinePair → Prop
  summableSchattenDecay : PrimitiveAffinePair → Prop
  dyadicDecay : PrimitiveAffinePair → Prop
  denominatorTail : PrimitiveAffinePair → Prop
  residualMixing : PrimitiveAffinePair → Prop
  smoothHardyLittlewood : PrimitiveAffinePair → Prop
  sharpWeightedHardyLittlewood : PrimitiveAffinePair → Prop
  primePowersNegligible : PrimitiveAffinePair → Prop
  primePairHardyLittlewood : PrimitiveAffinePair → Prop
  finiteFamilyHardyLittlewood : List PrimitiveAffinePair → Prop
  twoFamilyDensityRatio : PrimitiveAffinePair → PrimitiveAffinePair → Prop

namespace StrengthenedStatements

/-- The arithmetic admission conditions for one affine pair. -/
def Eligible
    (statements : StrengthenedStatements)
    (pair : PrimitiveAffinePair) : Prop :=
  statements.primitive pair ∧ statements.admissible pair

/-- Pointwise prime-pair closure for every member of an ordered registry. -/
def AllPrimePairs
    (statements : StrengthenedStatements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      statements.primePairHardyLittlewood pair ∧
        AllPrimePairs statements rest

end StrengthenedStatements

/-- Routine arithmetic admission data for a single pair. -/
structure PairAdmission
    (statements : StrengthenedStatements)
    (pair : PrimitiveAffinePair) where
  primitive : statements.primitive pair
  admissible : statements.admissible pair

/-- Routine admission data for an ordered finite registry. -/
def AllPairAdmissions
    (statements : StrengthenedStatements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      PairAdmission statements pair ∧
        AllPairAdmissions statements rest

/-- Exact implication spine from finite arithmetic to prime-pair asymptotics. -/
structure StrengthenedBridgeSpine (statements : StrengthenedStatements) where
  localFactorsOfEligible :
    ∀ pair,
      StrengthenedStatements.Eligible statements pair →
      statements.localFactors pair
  singularSeriesOfLocalFactors :
    ∀ pair,
      statements.localFactors pair →
      statements.singularSeriesIdentified pair
  finiteLocalModelOfSingularSeries :
    ∀ pair,
      statements.singularSeriesIdentified pair →
      statements.finiteLocalModel pair
  centeredDecompositionOfFiniteModel :
    ∀ pair,
      statements.finiteLocalModel pair →
      statements.centeredDecomposition pair
  rationalCharacterBridgeOfCentered :
    ∀ pair,
      statements.centeredDecomposition pair →
      statements.rationalCharacterBridge pair
  primePowersNegligibleOfEligible :
    ∀ pair,
      StrengthenedStatements.Eligible statements pair →
      statements.primePowersNegligible pair
  dyadicDecayOfSchatten :
    ∀ pair,
      statements.graphTensorRealization pair →
      statements.summableSchattenDecay pair →
      statements.dyadicDecay pair
  denominatorTailOfDyadic :
    ∀ pair,
      statements.dyadicDecay pair →
      statements.denominatorTail pair
  residualMixingOfTail :
    ∀ pair,
      statements.finiteLocalModel pair →
      statements.centeredDecomposition pair →
      statements.rationalCharacterBridge pair →
      statements.fixedDenominatorControl pair →
      statements.denominatorTail pair →
      statements.residualMixing pair
  smoothHardyLittlewoodOfResidual :
    ∀ pair,
      statements.singularSeriesIdentified pair →
      statements.residualMixing pair →
      statements.smoothHardyLittlewood pair
  sharpWeightedOfSmooth :
    ∀ pair,
      statements.smoothHardyLittlewood pair →
      statements.sharpWeightedHardyLittlewood pair
  primePairOfWeighted :
    ∀ pair,
      statements.primePowersNegligible pair →
      statements.sharpWeightedHardyLittlewood pair →
      statements.primePairHardyLittlewood pair
  finiteFamilyOfPointwise :
    ∀ registry,
      StrengthenedStatements.AllPrimePairs statements registry →
      statements.finiteFamilyHardyLittlewood registry
  twoFamilyRatioOfPointwise :
    ∀ first second,
      statements.primePairHardyLittlewood first →
      statements.primePairHardyLittlewood second →
      statements.twoFamilyDensityRatio first second

/--
AHVR-facing providers under the AX/WX convention.

`AX_AHVRPNT` is accepted at A-Tier. `WX_TWO_POINT_INPUT pair` remains an
unresolved pair-specific work axiom. Graph transport and Schatten decay are
separate theoremic outputs of those inputs.
-/
structure StrengthenedAHVRInterface
    (statements : StrengthenedStatements) where
  AX_AHVRPNT : Prop
  WX_TWO_POINT_INPUT : PrimitiveAffinePair → Prop
  fixedDenominatorClosure :
    ∀ pair,
      AX_AHVRPNT →
      statements.rationalCharacterBridge pair →
      statements.fixedDenominatorControl pair
  graphTensorClosure :
    ∀ pair,
      AX_AHVRPNT →
      WX_TWO_POINT_INPUT pair →
      statements.graphTensorRealization pair
  schattenClosure :
    ∀ pair,
      AX_AHVRPNT →
      WX_TWO_POINT_INPUT pair →
      statements.graphTensorRealization pair →
      statements.summableSchattenDecay pair

namespace StrengthenedAHVRInterface

/-- WX two-point input for every member of an ordered finite registry. -/
def AllWXTwoPointInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedAHVRInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      interface.WX_TWO_POINT_INPUT pair ∧
        AllWXTwoPointInputs interface rest

/-- Compatibility alias for the pre-convention registry name. -/
abbrev AllTwoPointInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedAHVRInterface statements) :
    List PrimitiveAffinePair → Prop :=
  AllWXTwoPointInputs interface

end StrengthenedAHVRInterface

end AttackOnHardyLittlewood
