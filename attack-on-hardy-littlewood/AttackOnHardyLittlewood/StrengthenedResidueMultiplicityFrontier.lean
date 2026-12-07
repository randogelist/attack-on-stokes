/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedPhaseIncrementFrontier

/-!
# Residue-multiplicity frontier beneath phase-increment resonance

The dyadic phase-resonance count is lowered to a rational modular model. Phase
rationalization, modulus reduction, conversion of a resonance band to a residue
window, and packing of that window are theoremic outputs. The remaining binary
input is a multiplicity estimate for every modular residue window, together
with a global spacing margin.
-/

namespace AttackOnHardyLittlewood

/--
Interface lowering phase-increment resonance counts to modular residue
multiplicity estimates.
-/
structure StrengthenedResidueMultiplicityFrontierInterface
    (statements : StrengthenedStatements) where
  downstream : StrengthenedPhaseIncrementFrontierInterface statements
  WX_PHASE_RESIDUE_MULTIPLICITY :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  WX_RESIDUE_MULTIPLICITY_MARGIN : PrimitiveAffinePair → Prop
  shiftedPhaseRationalization :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  reducedPhaseModulus :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  resonanceResidueWindow :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  residueWindowPacking :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  phaseRationalizationClosure :
    ∀ pair block cell shift band,
      downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT →
      downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.WX_GRAPH_TRANSPORT pair →
      shiftedPhaseRationalization pair block cell shift band
  reducedModulusClosure :
    ∀ pair block cell shift band,
      shiftedPhaseRationalization pair block cell shift band →
      reducedPhaseModulus pair block cell shift band
  resonanceWindowClosure :
    ∀ pair block cell shift band,
      shiftedPhaseRationalization pair block cell shift band →
      reducedPhaseModulus pair block cell shift band →
      resonanceResidueWindow pair block cell shift band
  residuePackingClosure :
    ∀ pair block cell shift band,
      reducedPhaseModulus pair block cell shift band →
      resonanceResidueWindow pair block cell shift band →
      residueWindowPacking pair block cell shift band
  resonantCountClosure :
    ∀ pair block cell shift band,
      shiftedPhaseRationalization pair block cell shift band →
      reducedPhaseModulus pair block cell shift band →
      resonanceResidueWindow pair block cell shift band →
      residueWindowPacking pair block cell shift band →
      WX_PHASE_RESIDUE_MULTIPLICITY pair block cell shift band →
      downstream.WX_RESONANT_PHASE_INCREMENT_COUNT pair block cell shift band
  phaseIncrementMarginClosure :
    ∀ pair,
      (∀ block cell shift band,
        WX_PHASE_RESIDUE_MULTIPLICITY pair block cell shift band) →
      WX_RESIDUE_MULTIPLICITY_MARGIN pair →
      downstream.WX_PHASE_INCREMENT_DECAY_MARGIN pair

/-- The irreducible modular-spacing work packet for one affine pair. -/
structure StrengthenedResidueMultiplicityPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedResidueMultiplicityFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed :
    interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.WX_GRAPH_TRANSPORT pair
  WX_PHASE_RESIDUE_MULTIPLICITY_closed :
    ∀ block cell shift band,
      interface.WX_PHASE_RESIDUE_MULTIPLICITY pair block cell shift band
  WX_RESIDUE_MULTIPLICITY_MARGIN_closed :
    interface.WX_RESIDUE_MULTIPLICITY_MARGIN pair

/-- Residue-multiplicity packets for an ordered finite registry. -/
def AllStrengthenedResidueMultiplicityPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedResidueMultiplicityFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedResidueMultiplicityPairWorkInputs interface pair ∧
        AllStrengthenedResidueMultiplicityPairWorkInputs interface rest

namespace StrengthenedResidueMultiplicityFrontierInterface

/-- Derive the phase-increment packet from modular residue multiplicity. -/
theorem pairWorkInputsToPhaseIncrement
    {statements : StrengthenedStatements}
    (interface : StrengthenedResidueMultiplicityFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (inputs : StrengthenedResidueMultiplicityPairWorkInputs interface pair) :
    StrengthenedPhaseIncrementPairWorkInputs interface.downstream pair := by
  let hRational : ∀ block cell shift band,
      interface.shiftedPhaseRationalization pair block cell shift band :=
    fun block cell shift band =>
      interface.phaseRationalizationClosure pair block cell shift band hAX
        inputs.WX_GRAPH_TRANSPORT_closed
  let hModulus : ∀ block cell shift band,
      interface.reducedPhaseModulus pair block cell shift band :=
    fun block cell shift band =>
      interface.reducedModulusClosure pair block cell shift band
        (hRational block cell shift band)
  let hWindow : ∀ block cell shift band,
      interface.resonanceResidueWindow pair block cell shift band :=
    fun block cell shift band =>
      interface.resonanceWindowClosure pair block cell shift band
        (hRational block cell shift band) (hModulus block cell shift band)
  let hPacking : ∀ block cell shift band,
      interface.residueWindowPacking pair block cell shift band :=
    fun block cell shift band =>
      interface.residuePackingClosure pair block cell shift band
        (hModulus block cell shift band) (hWindow block cell shift band)
  let hMultiplicity : ∀ block cell shift band,
      interface.WX_PHASE_RESIDUE_MULTIPLICITY pair block cell shift band :=
    inputs.WX_PHASE_RESIDUE_MULTIPLICITY_closed
  let hResonance : ∀ block cell shift band,
      interface.downstream.WX_RESONANT_PHASE_INCREMENT_COUNT
        pair block cell shift band :=
    fun block cell shift band =>
      interface.resonantCountClosure pair block cell shift band
        (hRational block cell shift band) (hModulus block cell shift band)
        (hWindow block cell shift band) (hPacking block cell shift band)
        (hMultiplicity block cell shift band)
  have hMargin : interface.downstream.WX_PHASE_INCREMENT_DECAY_MARGIN pair :=
    interface.phaseIncrementMarginClosure pair hMultiplicity
      inputs.WX_RESIDUE_MULTIPLICITY_MARGIN_closed
  exact
    { WX_GRAPH_TRANSPORT_closed := inputs.WX_GRAPH_TRANSPORT_closed
      WX_RESONANT_PHASE_INCREMENT_COUNT_closed := hResonance
      WX_PHASE_INCREMENT_DECAY_MARGIN_closed := hMargin }

/-- Convert a finite registry of modular packets to phase-increment packets. -/
theorem allPhaseIncrementWorkInputsOfResidueMultiplicity
    {statements : StrengthenedStatements}
    (interface : StrengthenedResidueMultiplicityFrontierInterface statements)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllStrengthenedResidueMultiplicityPairWorkInputs interface registry →
      AllStrengthenedPhaseIncrementPairWorkInputs interface.downstream registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedResidueMultiplicityPairWorkInputs interface pair ∧
          AllStrengthenedResidueMultiplicityPairWorkInputs interface rest at hInputs
      change
        StrengthenedPhaseIncrementPairWorkInputs interface.downstream pair ∧
          AllStrengthenedPhaseIncrementPairWorkInputs interface.downstream rest
      exact
        ⟨interface.pairWorkInputsToPhaseIncrement pair hAX hInputs.1,
          ih hInputs.2⟩

end StrengthenedResidueMultiplicityFrontierInterface

end AttackOnHardyLittlewood
