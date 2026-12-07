/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedDifferencedCellFrontier

/-!
# Phase-increment resonance frontier

The positive-shift correlation estimate is lowered to a phase-increment model.
The phase increment, shifted amplitude product, resonance-band decomposition,
and nonresonant geometric-sum estimate are theoremic outputs. The remaining
binary work input is a resonance-count estimate in every dyadic phase band,
together with a global margin sufficient to sum bands, shifts, cells, and
denominator blocks.
-/

namespace AttackOnHardyLittlewood

/-- A dyadic band for distance of a phase increment from resonance. -/
structure PhaseResonanceBand where
  level : Nat

/-- Interface lowering shifted-correlation decay to phase-resonance counting. -/
structure StrengthenedPhaseIncrementFrontierInterface
    (statements : StrengthenedStatements) where
  downstream : StrengthenedDifferencedCellFrontierInterface statements
  WX_RESONANT_PHASE_INCREMENT_COUNT :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  WX_PHASE_INCREMENT_DECAY_MARGIN : PrimitiveAffinePair → Prop
  shiftedPhaseIncrementRealization :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → Prop
  shiftedAmplitudeProductControl :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → Prop
  resonanceBandDecomposition :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → Prop
  nonresonantGeometricSumControl :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → PhaseResonanceBand → Prop
  phaseIncrementRealizationClosure :
    ∀ pair block cell shift,
      downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT →
      downstream.downstream.downstream.downstream.downstream.downstream.downstream.WX_GRAPH_TRANSPORT pair →
      downstream.downstream.cellPhaseRealization pair block cell →
      downstream.cellDifferencingRealization pair block cell →
      shiftedPhaseIncrementRealization pair block cell shift
  shiftedAmplitudeProductClosure :
    ∀ pair block cell shift,
      downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT →
      downstream.downstream.cellAmplitudeNormalization pair block cell →
      downstream.cellDifferencingRealization pair block cell →
      shiftedAmplitudeProductControl pair block cell shift
  resonanceBandDecompositionClosure :
    ∀ pair block cell shift,
      shiftedPhaseIncrementRealization pair block cell shift →
      downstream.downstream.cellPhaseSeparation pair block cell →
      resonanceBandDecomposition pair block cell shift
  nonresonantGeometricSumClosure :
    ∀ pair block cell shift band,
      shiftedPhaseIncrementRealization pair block cell shift →
      shiftedAmplitudeProductControl pair block cell shift →
      resonanceBandDecomposition pair block cell shift →
      nonresonantGeometricSumControl pair block cell shift band
  shiftedCorrelationDecayClosure :
    ∀ pair block cell shift,
      shiftedPhaseIncrementRealization pair block cell shift →
      shiftedAmplitudeProductControl pair block cell shift →
      resonanceBandDecomposition pair block cell shift →
      (∀ band, nonresonantGeometricSumControl pair block cell shift band) →
      (∀ band, WX_RESONANT_PHASE_INCREMENT_COUNT pair block cell shift band) →
      WX_PHASE_INCREMENT_DECAY_MARGIN pair →
      downstream.WX_SHIFTED_CELL_CORRELATION_DECAY pair block cell shift
  differencingMarginClosure :
    ∀ pair,
      (∀ block cell shift band,
        WX_RESONANT_PHASE_INCREMENT_COUNT pair block cell shift band) →
      WX_PHASE_INCREMENT_DECAY_MARGIN pair →
      downstream.WX_DIFFERENCING_DECAY_MARGIN pair

/-- The irreducible phase-resonance work packet for one affine pair. -/
structure StrengthenedPhaseIncrementPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedPhaseIncrementFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed :
    interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.WX_GRAPH_TRANSPORT pair
  WX_RESONANT_PHASE_INCREMENT_COUNT_closed :
    ∀ block cell shift band,
      interface.WX_RESONANT_PHASE_INCREMENT_COUNT pair block cell shift band
  WX_PHASE_INCREMENT_DECAY_MARGIN_closed :
    interface.WX_PHASE_INCREMENT_DECAY_MARGIN pair

/-- Phase-resonance packets for an ordered finite registry. -/
def AllStrengthenedPhaseIncrementPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedPhaseIncrementFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedPhaseIncrementPairWorkInputs interface pair ∧
        AllStrengthenedPhaseIncrementPairWorkInputs interface rest

namespace StrengthenedPhaseIncrementFrontierInterface

/-- Derive the differenced-cell packet from phase-resonance counting. -/
theorem pairWorkInputsToDifferencedCell
    {statements : StrengthenedStatements}
    (interface : StrengthenedPhaseIncrementFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (inputs : StrengthenedPhaseIncrementPairWorkInputs interface pair) :
    StrengthenedDifferencedCellPairWorkInputs interface.downstream pair := by
  let hDecomposition : ∀ block,
      interface.downstream.downstream.downstream.downstream.downstream.downstream.blockVaughanDecomposition
        pair block :=
    fun block =>
      interface.downstream.downstream.downstream.downstream.downstream.downstream.vaughanDecompositionClosure
        pair block hAX inputs.WX_GRAPH_TRANSPORT_closed
  let hKernel : ∀ block,
      interface.downstream.downstream.downstream.downstream.downstream.blockTypeIIKernelRealization
        pair block :=
    fun block =>
      interface.downstream.downstream.downstream.downstream.downstream.typeIIKernelRealizationClosure
        pair block hAX inputs.WX_GRAPH_TRANSPORT_closed (hDecomposition block)
  let hGram : ∀ block,
      interface.downstream.downstream.downstream.downstream.blockGramRealization pair block :=
    fun block =>
      interface.downstream.downstream.downstream.downstream.gramRealizationClosure
        pair block hAX inputs.WX_GRAPH_TRANSPORT_closed (hKernel block)
  let hEntry : ∀ block,
      interface.downstream.downstream.downstream.blockGramEntryRealization pair block :=
    fun block =>
      interface.downstream.downstream.downstream.gramEntryRealizationClosure
        pair block hAX inputs.WX_GRAPH_TRANSPORT_closed (hGram block)
  let hPhase : ∀ block cell,
      interface.downstream.downstream.cellPhaseRealization pair block cell :=
    fun block cell =>
      interface.downstream.downstream.phaseRealizationClosure pair block cell hAX
        inputs.WX_GRAPH_TRANSPORT_closed (hEntry block)
  let hSeparation : ∀ block cell,
      interface.downstream.downstream.cellPhaseSeparation pair block cell :=
    fun block cell =>
      interface.downstream.downstream.phaseSeparationClosure pair block cell
        (hEntry block) (hPhase block cell)
  let hAmplitude : ∀ block cell,
      interface.downstream.downstream.cellAmplitudeNormalization pair block cell :=
    fun block cell =>
      interface.downstream.downstream.amplitudeNormalizationClosure pair block cell hAX
        (hEntry block)
  let hDifferencing : ∀ block cell,
      interface.downstream.cellDifferencingRealization pair block cell :=
    fun block cell =>
      interface.downstream.differencingRealizationClosure pair block cell hAX
        (hPhase block cell) (hAmplitude block cell)
  let hIncrement : ∀ block cell shift,
      interface.shiftedPhaseIncrementRealization pair block cell shift :=
    fun block cell shift =>
      interface.phaseIncrementRealizationClosure pair block cell shift hAX
        inputs.WX_GRAPH_TRANSPORT_closed (hPhase block cell)
        (hDifferencing block cell)
  let hAmplitudeProduct : ∀ block cell shift,
      interface.shiftedAmplitudeProductControl pair block cell shift :=
    fun block cell shift =>
      interface.shiftedAmplitudeProductClosure pair block cell shift hAX
        (hAmplitude block cell) (hDifferencing block cell)
  let hBands : ∀ block cell shift,
      interface.resonanceBandDecomposition pair block cell shift :=
    fun block cell shift =>
      interface.resonanceBandDecompositionClosure pair block cell shift
        (hIncrement block cell shift) (hSeparation block cell)
  let hNonresonant : ∀ block cell shift band,
      interface.nonresonantGeometricSumControl pair block cell shift band :=
    fun block cell shift band =>
      interface.nonresonantGeometricSumClosure pair block cell shift band
        (hIncrement block cell shift) (hAmplitudeProduct block cell shift)
        (hBands block cell shift)
  let hResonance : ∀ block cell shift band,
      interface.WX_RESONANT_PHASE_INCREMENT_COUNT pair block cell shift band :=
    inputs.WX_RESONANT_PHASE_INCREMENT_COUNT_closed
  let hShifted : ∀ block cell shift,
      interface.downstream.WX_SHIFTED_CELL_CORRELATION_DECAY
        pair block cell shift :=
    fun block cell shift =>
      interface.shiftedCorrelationDecayClosure pair block cell shift
        (hIncrement block cell shift) (hAmplitudeProduct block cell shift)
        (hBands block cell shift) (hNonresonant block cell shift)
        (hResonance block cell shift)
        inputs.WX_PHASE_INCREMENT_DECAY_MARGIN_closed
  have hMargin : interface.downstream.WX_DIFFERENCING_DECAY_MARGIN pair :=
    interface.differencingMarginClosure pair hResonance
      inputs.WX_PHASE_INCREMENT_DECAY_MARGIN_closed
  exact
    { WX_GRAPH_TRANSPORT_closed := inputs.WX_GRAPH_TRANSPORT_closed
      WX_SHIFTED_CELL_CORRELATION_DECAY_closed := hShifted
      WX_DIFFERENCING_DECAY_MARGIN_closed := hMargin }

/-- Convert a finite registry of resonance packets to differenced-cell packets. -/
theorem allDifferencedCellWorkInputsOfPhaseIncrement
    {statements : StrengthenedStatements}
    (interface : StrengthenedPhaseIncrementFrontierInterface statements)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllStrengthenedPhaseIncrementPairWorkInputs interface registry →
      AllStrengthenedDifferencedCellPairWorkInputs interface.downstream registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedPhaseIncrementPairWorkInputs interface pair ∧
          AllStrengthenedPhaseIncrementPairWorkInputs interface rest at hInputs
      change
        StrengthenedDifferencedCellPairWorkInputs interface.downstream pair ∧
          AllStrengthenedDifferencedCellPairWorkInputs interface.downstream rest
      exact
        ⟨interface.pairWorkInputsToDifferencedCell pair hAX hInputs.1,
          ih hInputs.2⟩

end StrengthenedPhaseIncrementFrontierInterface

end AttackOnHardyLittlewood
