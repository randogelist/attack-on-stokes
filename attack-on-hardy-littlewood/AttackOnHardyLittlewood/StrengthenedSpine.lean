/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.AffinePair

/-!
# Strengthened affine Hardy--Littlewood spine

The contract separates the finite arithmetic trunk, the one-point character
bridge, the affine graph-tensor realization, the summable Schatten decay
frontier, and the downstream Hardy--Littlewood closures.  No research premise
is asserted by defining these structures.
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

/--
Exact implication spine from finite arithmetic to prime-pair asymptotics.

The graph-tensor realization and summable Schatten decay are not supplied by
this structure.  They enter through `StrengthenedAHVRInterface` below.
-/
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
AHVR-facing providers for the one-point and genuinely two-point parts.

The fixed-denominator closure is allowed to use the rational-character bridge.
The graph realization and Schatten decay remain separate so that successful
formalization of the transport theorem cannot be confused with the analytic
mixing estimate.
-/
structure StrengthenedAHVRInterface
    (statements : StrengthenedStatements) where
  ahvrpnt : Prop
  twoPointInput : PrimitiveAffinePair → Prop
  fixedDenominatorClosure :
    ∀ pair,
      ahvrpnt →
      statements.rationalCharacterBridge pair →
      statements.fixedDenominatorControl pair
  graphTensorClosure :
    ∀ pair,
      ahvrpnt →
      twoPointInput pair →
      statements.graphTensorRealization pair
  schattenClosure :
    ∀ pair,
      ahvrpnt →
      twoPointInput pair →
      statements.graphTensorRealization pair →
      statements.summableSchattenDecay pair

namespace StrengthenedAHVRInterface

/-- Two-point input for every member of an ordered finite registry. -/
def AllTwoPointInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedAHVRInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      interface.twoPointInput pair ∧
        AllTwoPointInputs interface rest

end StrengthenedAHVRInterface

end AttackOnHardyLittlewood
