/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedResidueMultiplicityFrontier

/-!
# Congruence-fiber frontier beneath residue multiplicity

The modular residue-multiplicity estimate is lowered to one explicit affine
congruence fiber.  Identification of the phase condition with that congruence
and a global summability margin remain work inputs.  The following stages are
kept theoremic:

* identification of the coefficient coming from the affine determinant;
* gcd control for the coefficient and modulus;
* the solvability classification for a linear congruence;
* exact cardinality of a complete residue fiber;
* intersection of that fiber with the resonance residue window.

Thus the downstream residue count is no longer an opaque primitive input.
-/

namespace AttackOnHardyLittlewood

/-- Concrete data for a linear congruence `coefficient * n = target (mod modulus)`. -/
structure AffineCongruenceFiber where
  coefficient : Nat
  target : Nat
  modulus : Nat
  modulusPositive : 0 < modulus

namespace AffineCongruenceFiber

/-- The natural multiplicity parameter for a linear congruence fiber. -/
def fiberGcd (fiber : AffineCongruenceFiber) : Nat :=
  Nat.gcd fiber.coefficient fiber.modulus

end AffineCongruenceFiber

/--
Interface lowering phase-residue multiplicity to exact linear-congruence
fiber arithmetic.
-/
structure StrengthenedCongruenceFiberFrontierInterface
    (statements : StrengthenedStatements) where
  downstream : StrengthenedResidueMultiplicityFrontierInterface statements
  congruenceFiber :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → AffineCongruenceFiber
  WX_PHASE_AFFINE_CONGRUENCE :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  WX_CONGRUENCE_FIBER_MARGIN : PrimitiveAffinePair → Prop
  affineCongruenceRealization :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  determinantCoefficientIdentification :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  congruenceGcdControl :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  congruenceSolvabilityClassification :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  exactCongruenceFiberCardinality :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  residueWindowFiberBound :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  affineCongruenceRealizationClosure :
    ∀ pair block cell shift band,
      downstream.shiftedPhaseRationalization pair block cell shift band →
      downstream.reducedPhaseModulus pair block cell shift band →
      WX_PHASE_AFFINE_CONGRUENCE pair block cell shift band →
      affineCongruenceRealization pair block cell shift band
  determinantCoefficientClosure :
    ∀ pair block cell shift band,
      affineCongruenceRealization pair block cell shift band →
      determinantCoefficientIdentification pair block cell shift band
  gcdControlClosure :
    ∀ pair block cell shift band,
      determinantCoefficientIdentification pair block cell shift band →
      downstream.reducedPhaseModulus pair block cell shift band →
      congruenceGcdControl pair block cell shift band
  solvabilityClassificationClosure :
    ∀ pair block cell shift band,
      affineCongruenceRealization pair block cell shift band →
      congruenceGcdControl pair block cell shift band →
      congruenceSolvabilityClassification pair block cell shift band
  exactFiberCardinalityClosure :
    ∀ pair block cell shift band,
      congruenceSolvabilityClassification pair block cell shift band →
      congruenceGcdControl pair block cell shift band →
      exactCongruenceFiberCardinality pair block cell shift band
  residueWindowFiberBoundClosure :
    ∀ pair block cell shift band,
      downstream.resonanceResidueWindow pair block cell shift band →
      downstream.residueWindowPacking pair block cell shift band →
      exactCongruenceFiberCardinality pair block cell shift band →
      residueWindowFiberBound pair block cell shift band
  residueMultiplicityClosure :
    ∀ pair block cell shift band,
      affineCongruenceRealization pair block cell shift band →
      determinantCoefficientIdentification pair block cell shift band →
      congruenceGcdControl pair block cell shift band →
      congruenceSolvabilityClassification pair block cell shift band →
      exactCongruenceFiberCardinality pair block cell shift band →
      residueWindowFiberBound pair block cell shift band →
      downstream.WX_PHASE_RESIDUE_MULTIPLICITY pair block cell shift band
  residueMultiplicityMarginClosure :
    ∀ pair,
      (∀ block cell shift band,
        WX_PHASE_AFFINE_CONGRUENCE pair block cell shift band) →
      WX_CONGRUENCE_FIBER_MARGIN pair →
      downstream.WX_RESIDUE_MULTIPLICITY_MARGIN pair

/-- The irreducible phase-congruence work packet for one affine pair. -/
structure StrengthenedCongruenceFiberPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedCongruenceFiberFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed :
    interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.WX_GRAPH_TRANSPORT pair
  WX_PHASE_AFFINE_CONGRUENCE_closed :
    ∀ block cell shift band,
      interface.WX_PHASE_AFFINE_CONGRUENCE pair block cell shift band
  WX_CONGRUENCE_FIBER_MARGIN_closed :
    interface.WX_CONGRUENCE_FIBER_MARGIN pair

/-- Congruence-fiber packets for an ordered finite registry. -/
def AllStrengthenedCongruenceFiberPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedCongruenceFiberFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedCongruenceFiberPairWorkInputs interface pair ∧
        AllStrengthenedCongruenceFiberPairWorkInputs interface rest

namespace StrengthenedCongruenceFiberFrontierInterface

/-- Derive the residue-multiplicity packet from explicit congruence fibers. -/
theorem pairWorkInputsToResidueMultiplicity
    {statements : StrengthenedStatements}
    (interface : StrengthenedCongruenceFiberFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (inputs : StrengthenedCongruenceFiberPairWorkInputs interface pair) :
    StrengthenedResidueMultiplicityPairWorkInputs interface.downstream pair := by
  let hRational : ∀ block cell shift band,
      interface.downstream.shiftedPhaseRationalization pair block cell shift band :=
    fun block cell shift band =>
      interface.downstream.phaseRationalizationClosure pair block cell shift band
        hAX inputs.WX_GRAPH_TRANSPORT_closed
  let hModulus : ∀ block cell shift band,
      interface.downstream.reducedPhaseModulus pair block cell shift band :=
    fun block cell shift band =>
      interface.downstream.reducedModulusClosure pair block cell shift band
        (hRational block cell shift band)
  let hWindow : ∀ block cell shift band,
      interface.downstream.resonanceResidueWindow pair block cell shift band :=
    fun block cell shift band =>
      interface.downstream.resonanceWindowClosure pair block cell shift band
        (hRational block cell shift band) (hModulus block cell shift band)
  let hPacking : ∀ block cell shift band,
      interface.downstream.residueWindowPacking pair block cell shift band :=
    fun block cell shift band =>
      interface.downstream.residuePackingClosure pair block cell shift band
        (hModulus block cell shift band) (hWindow block cell shift band)
  let hWX : ∀ block cell shift band,
      interface.WX_PHASE_AFFINE_CONGRUENCE pair block cell shift band :=
    inputs.WX_PHASE_AFFINE_CONGRUENCE_closed
  let hAffine : ∀ block cell shift band,
      interface.affineCongruenceRealization pair block cell shift band :=
    fun block cell shift band =>
      interface.affineCongruenceRealizationClosure pair block cell shift band
        (hRational block cell shift band) (hModulus block cell shift band)
        (hWX block cell shift band)
  let hDeterminant : ∀ block cell shift band,
      interface.determinantCoefficientIdentification pair block cell shift band :=
    fun block cell shift band =>
      interface.determinantCoefficientClosure pair block cell shift band
        (hAffine block cell shift band)
  let hGcd : ∀ block cell shift band,
      interface.congruenceGcdControl pair block cell shift band :=
    fun block cell shift band =>
      interface.gcdControlClosure pair block cell shift band
        (hDeterminant block cell shift band) (hModulus block cell shift band)
  let hSolvability : ∀ block cell shift band,
      interface.congruenceSolvabilityClassification pair block cell shift band :=
    fun block cell shift band =>
      interface.solvabilityClassificationClosure pair block cell shift band
        (hAffine block cell shift band) (hGcd block cell shift band)
  let hCardinality : ∀ block cell shift band,
      interface.exactCongruenceFiberCardinality pair block cell shift band :=
    fun block cell shift band =>
      interface.exactFiberCardinalityClosure pair block cell shift band
        (hSolvability block cell shift band) (hGcd block cell shift band)
  let hIntersection : ∀ block cell shift band,
      interface.residueWindowFiberBound pair block cell shift band :=
    fun block cell shift band =>
      interface.residueWindowFiberBoundClosure pair block cell shift band
        (hWindow block cell shift band) (hPacking block cell shift band)
        (hCardinality block cell shift band)
  let hMultiplicity : ∀ block cell shift band,
      interface.downstream.WX_PHASE_RESIDUE_MULTIPLICITY
        pair block cell shift band :=
    fun block cell shift band =>
      interface.residueMultiplicityClosure pair block cell shift band
        (hAffine block cell shift band) (hDeterminant block cell shift band)
        (hGcd block cell shift band) (hSolvability block cell shift band)
        (hCardinality block cell shift band) (hIntersection block cell shift band)
  have hMargin : interface.downstream.WX_RESIDUE_MULTIPLICITY_MARGIN pair :=
    interface.residueMultiplicityMarginClosure pair hWX
      inputs.WX_CONGRUENCE_FIBER_MARGIN_closed
  exact
    { WX_GRAPH_TRANSPORT_closed := inputs.WX_GRAPH_TRANSPORT_closed
      WX_PHASE_RESIDUE_MULTIPLICITY_closed := hMultiplicity
      WX_RESIDUE_MULTIPLICITY_MARGIN_closed := hMargin }

/-- Convert a finite registry of congruence packets to modular packets. -/
theorem allResidueMultiplicityWorkInputsOfCongruenceFiber
    {statements : StrengthenedStatements}
    (interface : StrengthenedCongruenceFiberFrontierInterface statements)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllStrengthenedCongruenceFiberPairWorkInputs interface registry →
      AllStrengthenedResidueMultiplicityPairWorkInputs interface.downstream registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedCongruenceFiberPairWorkInputs interface pair ∧
          AllStrengthenedCongruenceFiberPairWorkInputs interface rest at hInputs
      change
        StrengthenedResidueMultiplicityPairWorkInputs interface.downstream pair ∧
          AllStrengthenedResidueMultiplicityPairWorkInputs interface.downstream rest
      exact
        ⟨interface.pairWorkInputsToResidueMultiplicity pair hAX hInputs.1,
          ih hInputs.2⟩

end StrengthenedCongruenceFiberFrontierInterface

end AttackOnHardyLittlewood
