/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedOscillatoryCellFrontier

/-!
# Differenced-cell frontier beneath oscillatory cancellation

A cellwise oscillatory sum is lowered through a van-der-Corput-style
differencing identity. Phase data and the zero-shift contribution are theoremic.
The remaining binary input is decay of every positive shifted correlation,
together with a global margin sufficient to sum the shifts and dyadic blocks.
-/

namespace AttackOnHardyLittlewood

/-- A positive differencing shift. -/
structure PositiveDifferenceShift where
  shift : Nat
  positive : 0 < shift

/-- Interface lowering cellwise cancellation to shifted-correlation decay. -/
structure StrengthenedDifferencedCellFrontierInterface
    (statements : StrengthenedStatements) where
  downstream : StrengthenedOscillatoryCellFrontierInterface statements
  WX_SHIFTED_CELL_CORRELATION_DECAY :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell →
      PositiveDifferenceShift → Prop
  WX_DIFFERENCING_DECAY_MARGIN : PrimitiveAffinePair → Prop
  cellDifferencingRealization :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell → Prop
  cellZeroShiftEnergyControl :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell → Prop
  cellShiftPacking :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell → Prop
  differencingRealizationClosure :
    ∀ pair block cell,
      downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT →
      downstream.cellPhaseRealization pair block cell →
      downstream.cellAmplitudeNormalization pair block cell →
      cellDifferencingRealization pair block cell
  zeroShiftEnergyClosure :
    ∀ pair block cell,
      downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT →
      downstream.cellAmplitudeNormalization pair block cell →
      cellZeroShiftEnergyControl pair block cell
  shiftPackingClosure :
    ∀ pair block cell,
      downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT →
      downstream.cellPhaseSeparation pair block cell →
      cellShiftPacking pair block cell
  oscillatoryCancellationClosure :
    ∀ pair block cell,
      downstream.cellPhaseRealization pair block cell →
      downstream.cellPhaseSeparation pair block cell →
      downstream.cellAmplitudeNormalization pair block cell →
      cellDifferencingRealization pair block cell →
      cellZeroShiftEnergyControl pair block cell →
      cellShiftPacking pair block cell →
      (∀ shift, WX_SHIFTED_CELL_CORRELATION_DECAY pair block cell shift) →
      WX_DIFFERENCING_DECAY_MARGIN pair →
      downstream.WX_CELL_OSCILLATORY_CANCELLATION pair block cell
  oscillatoryMarginClosure :
    ∀ pair,
      (∀ block cell shift,
        WX_SHIFTED_CELL_CORRELATION_DECAY pair block cell shift) →
      WX_DIFFERENCING_DECAY_MARGIN pair →
      downstream.WX_OSCILLATORY_DECAY_MARGIN pair

/-- The irreducible shifted-correlation work packet for one affine pair. -/
structure StrengthenedDifferencedCellPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedDifferencedCellFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed :
    interface.downstream.downstream.downstream.downstream.downstream.downstream.WX_GRAPH_TRANSPORT pair
  WX_SHIFTED_CELL_CORRELATION_DECAY_closed :
    ∀ block cell shift,
      interface.WX_SHIFTED_CELL_CORRELATION_DECAY pair block cell shift
  WX_DIFFERENCING_DECAY_MARGIN_closed :
    interface.WX_DIFFERENCING_DECAY_MARGIN pair

/-- Shifted-correlation packets for an ordered finite registry. -/
def AllStrengthenedDifferencedCellPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedDifferencedCellFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedDifferencedCellPairWorkInputs interface pair ∧
        AllStrengthenedDifferencedCellPairWorkInputs interface rest

namespace StrengthenedDifferencedCellFrontierInterface

/-- Derive the oscillatory-cell packet from shifted-correlation decay. -/
theorem pairWorkInputsToOscillatoryCell
    {statements : StrengthenedStatements}
    (interface : StrengthenedDifferencedCellFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (inputs : StrengthenedDifferencedCellPairWorkInputs interface pair) :
    StrengthenedOscillatoryCellPairWorkInputs interface.downstream pair := by
  let hDecomposition : ∀ block,
      interface.downstream.downstream.downstream.downstream.downstream.blockVaughanDecomposition
        pair block :=
    fun block =>
      interface.downstream.downstream.downstream.downstream.downstream.vaughanDecompositionClosure
        pair block hAX inputs.WX_GRAPH_TRANSPORT_closed
  let hKernel : ∀ block,
      interface.downstream.downstream.downstream.downstream.blockTypeIIKernelRealization
        pair block :=
    fun block =>
      interface.downstream.downstream.downstream.downstream.typeIIKernelRealizationClosure
        pair block hAX inputs.WX_GRAPH_TRANSPORT_closed (hDecomposition block)
  let hGram : ∀ block,
      interface.downstream.downstream.downstream.blockGramRealization pair block :=
    fun block =>
      interface.downstream.downstream.downstream.gramRealizationClosure pair block
        hAX inputs.WX_GRAPH_TRANSPORT_closed (hKernel block)
  let hEntry : ∀ block,
      interface.downstream.downstream.blockGramEntryRealization pair block :=
    fun block =>
      interface.downstream.downstream.gramEntryRealizationClosure pair block hAX
        inputs.WX_GRAPH_TRANSPORT_closed (hGram block)
  let hPhase : ∀ block cell,
      interface.downstream.cellPhaseRealization pair block cell :=
    fun block cell =>
      interface.downstream.phaseRealizationClosure pair block cell hAX
        inputs.WX_GRAPH_TRANSPORT_closed (hEntry block)
  let hSeparation : ∀ block cell,
      interface.downstream.cellPhaseSeparation pair block cell :=
    fun block cell =>
      interface.downstream.phaseSeparationClosure pair block cell
        (hEntry block) (hPhase block cell)
  let hAmplitude : ∀ block cell,
      interface.downstream.cellAmplitudeNormalization pair block cell :=
    fun block cell =>
      interface.downstream.amplitudeNormalizationClosure pair block cell hAX
        (hEntry block)
  let hDifferencing : ∀ block cell,
      interface.cellDifferencingRealization pair block cell :=
    fun block cell => interface.differencingRealizationClosure pair block cell hAX
      (hPhase block cell) (hAmplitude block cell)
  let hZero : ∀ block cell,
      interface.cellZeroShiftEnergyControl pair block cell :=
    fun block cell => interface.zeroShiftEnergyClosure pair block cell hAX
      (hAmplitude block cell)
  let hPacking : ∀ block cell,
      interface.cellShiftPacking pair block cell :=
    fun block cell => interface.shiftPackingClosure pair block cell hAX
      (hSeparation block cell)
  let hShift : ∀ block cell shift,
      interface.WX_SHIFTED_CELL_CORRELATION_DECAY pair block cell shift :=
    inputs.WX_SHIFTED_CELL_CORRELATION_DECAY_closed
  let hCancellation : ∀ block cell,
      interface.downstream.WX_CELL_OSCILLATORY_CANCELLATION pair block cell :=
    fun block cell => interface.oscillatoryCancellationClosure pair block cell
      (hPhase block cell) (hSeparation block cell) (hAmplitude block cell)
      (hDifferencing block cell) (hZero block cell) (hPacking block cell)
      (hShift block cell) inputs.WX_DIFFERENCING_DECAY_MARGIN_closed
  have hMargin : interface.downstream.WX_OSCILLATORY_DECAY_MARGIN pair :=
    interface.oscillatoryMarginClosure pair hShift
      inputs.WX_DIFFERENCING_DECAY_MARGIN_closed
  exact
    { WX_GRAPH_TRANSPORT_closed := inputs.WX_GRAPH_TRANSPORT_closed
      WX_CELL_OSCILLATORY_CANCELLATION_closed := hCancellation
      WX_OSCILLATORY_DECAY_MARGIN_closed := hMargin }

/-- Convert a finite registry of shifted packets to oscillatory-cell packets. -/
theorem allOscillatoryCellWorkInputsOfDifferencedCell
    {statements : StrengthenedStatements}
    (interface : StrengthenedDifferencedCellFrontierInterface statements)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllStrengthenedDifferencedCellPairWorkInputs interface registry →
      AllStrengthenedOscillatoryCellPairWorkInputs interface.downstream registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedDifferencedCellPairWorkInputs interface pair ∧
          AllStrengthenedDifferencedCellPairWorkInputs interface rest at hInputs
      change
        StrengthenedOscillatoryCellPairWorkInputs interface.downstream pair ∧
          AllStrengthenedOscillatoryCellPairWorkInputs interface.downstream rest
      exact
        ⟨interface.pairWorkInputsToOscillatoryCell pair hAX hInputs.1,
          ih hInputs.2⟩

end StrengthenedDifferencedCellFrontierInterface

end AttackOnHardyLittlewood
