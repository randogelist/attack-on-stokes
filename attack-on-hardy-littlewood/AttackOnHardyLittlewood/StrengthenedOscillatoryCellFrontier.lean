/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedGramEntryFrontier

/-!
# Oscillatory-cell frontier beneath entrywise Gram decay

Each off-diagonal Gram entry is lowered to a phase-realized oscillatory sum.
Phase realization, phase separation, and amplitude normalization are theoremic
outputs.  The remaining binary work input is cancellation of the normalized
oscillatory sum for every cell and dyadic block, together with a global margin.
-/

namespace AttackOnHardyLittlewood

/-- Interface lowering entrywise Gram decay to oscillatory-sum cancellation. -/
structure StrengthenedOscillatoryCellFrontierInterface
    (statements : StrengthenedStatements) where
  downstream : StrengthenedGramEntryFrontierInterface statements
  WX_CELL_OSCILLATORY_CANCELLATION :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell → Prop
  WX_OSCILLATORY_DECAY_MARGIN : PrimitiveAffinePair → Prop
  cellPhaseRealization :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell → Prop
  cellPhaseSeparation :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell → Prop
  cellAmplitudeNormalization :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell → Prop
  phaseRealizationClosure :
    ∀ pair block cell,
      downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT →
      downstream.downstream.downstream.downstream.downstream.WX_GRAPH_TRANSPORT pair →
      downstream.blockGramEntryRealization pair block →
      cellPhaseRealization pair block cell
  phaseSeparationClosure :
    ∀ pair block cell,
      downstream.blockGramEntryRealization pair block →
      cellPhaseRealization pair block cell →
      cellPhaseSeparation pair block cell
  amplitudeNormalizationClosure :
    ∀ pair block cell,
      downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT →
      downstream.blockGramEntryRealization pair block →
      cellAmplitudeNormalization pair block cell
  gramEntryDecayClosure :
    ∀ pair block cell,
      cellPhaseRealization pair block cell →
      cellPhaseSeparation pair block cell →
      cellAmplitudeNormalization pair block cell →
      WX_CELL_OSCILLATORY_CANCELLATION pair block cell →
      downstream.WX_CELL_GRAM_ENTRY_DECAY pair block cell
  entryMarginClosure :
    ∀ pair,
      (∀ block cell, WX_CELL_OSCILLATORY_CANCELLATION pair block cell) →
      WX_OSCILLATORY_DECAY_MARGIN pair →
      downstream.WX_ENTRY_DECAY_MARGIN pair

/-- The irreducible oscillatory-cell work packet for one affine pair. -/
structure StrengthenedOscillatoryCellPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedOscillatoryCellFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed :
    interface.downstream.downstream.downstream.downstream.downstream.WX_GRAPH_TRANSPORT pair
  WX_CELL_OSCILLATORY_CANCELLATION_closed :
    ∀ block cell,
      interface.WX_CELL_OSCILLATORY_CANCELLATION pair block cell
  WX_OSCILLATORY_DECAY_MARGIN_closed :
    interface.WX_OSCILLATORY_DECAY_MARGIN pair

/-- Oscillatory-cell packets for an ordered finite registry. -/
def AllStrengthenedOscillatoryCellPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedOscillatoryCellFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedOscillatoryCellPairWorkInputs interface pair ∧
        AllStrengthenedOscillatoryCellPairWorkInputs interface rest

namespace StrengthenedOscillatoryCellFrontierInterface

/-- Derive the entrywise Gram packet from cellwise oscillatory cancellation. -/
theorem pairWorkInputsToGramEntry
    {statements : StrengthenedStatements}
    (interface : StrengthenedOscillatoryCellFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (inputs : StrengthenedOscillatoryCellPairWorkInputs interface pair) :
    StrengthenedGramEntryPairWorkInputs interface.downstream pair := by
  let hDecomposition : ∀ block,
      interface.downstream.downstream.downstream.downstream.blockVaughanDecomposition
        pair block :=
    fun block =>
      interface.downstream.downstream.downstream.downstream.vaughanDecompositionClosure
        pair block hAX inputs.WX_GRAPH_TRANSPORT_closed
  let hKernel : ∀ block,
      interface.downstream.downstream.downstream.blockTypeIIKernelRealization
        pair block :=
    fun block =>
      interface.downstream.downstream.downstream.typeIIKernelRealizationClosure
        pair block hAX inputs.WX_GRAPH_TRANSPORT_closed (hDecomposition block)
  let hGram : ∀ block,
      interface.downstream.downstream.blockGramRealization pair block :=
    fun block =>
      interface.downstream.downstream.gramRealizationClosure pair block hAX
        inputs.WX_GRAPH_TRANSPORT_closed (hKernel block)
  let hEntry : ∀ block,
      interface.downstream.blockGramEntryRealization pair block :=
    fun block =>
      interface.downstream.gramEntryRealizationClosure pair block hAX
        inputs.WX_GRAPH_TRANSPORT_closed (hGram block)
  let hPhase : ∀ block cell,
      interface.cellPhaseRealization pair block cell :=
    fun block cell => interface.phaseRealizationClosure pair block cell hAX
      inputs.WX_GRAPH_TRANSPORT_closed (hEntry block)
  let hSeparation : ∀ block cell,
      interface.cellPhaseSeparation pair block cell :=
    fun block cell => interface.phaseSeparationClosure pair block cell
      (hEntry block) (hPhase block cell)
  let hAmplitude : ∀ block cell,
      interface.cellAmplitudeNormalization pair block cell :=
    fun block cell => interface.amplitudeNormalizationClosure pair block cell hAX
      (hEntry block)
  let hCancellation : ∀ block cell,
      interface.WX_CELL_OSCILLATORY_CANCELLATION pair block cell :=
    inputs.WX_CELL_OSCILLATORY_CANCELLATION_closed
  let hCellDecay : ∀ block cell,
      interface.downstream.WX_CELL_GRAM_ENTRY_DECAY pair block cell :=
    fun block cell => interface.gramEntryDecayClosure pair block cell
      (hPhase block cell) (hSeparation block cell) (hAmplitude block cell)
      (hCancellation block cell)
  have hMargin : interface.downstream.WX_ENTRY_DECAY_MARGIN pair :=
    interface.entryMarginClosure pair hCancellation
      inputs.WX_OSCILLATORY_DECAY_MARGIN_closed
  exact
    { WX_GRAPH_TRANSPORT_closed := inputs.WX_GRAPH_TRANSPORT_closed
      WX_CELL_GRAM_ENTRY_DECAY_closed := hCellDecay
      WX_ENTRY_DECAY_MARGIN_closed := hMargin }

/-- Convert a finite registry of oscillatory packets to entrywise Gram packets. -/
theorem allGramEntryWorkInputsOfOscillatoryCell
    {statements : StrengthenedStatements}
    (interface : StrengthenedOscillatoryCellFrontierInterface statements)
    (hAX :
      interface.downstream.downstream.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllStrengthenedOscillatoryCellPairWorkInputs interface registry →
      AllStrengthenedGramEntryPairWorkInputs interface.downstream registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedOscillatoryCellPairWorkInputs interface pair ∧
          AllStrengthenedOscillatoryCellPairWorkInputs interface rest at hInputs
      change
        StrengthenedGramEntryPairWorkInputs interface.downstream pair ∧
          AllStrengthenedGramEntryPairWorkInputs interface.downstream rest
      exact
        ⟨interface.pairWorkInputsToGramEntry pair hAX hInputs.1,
          ih hInputs.2⟩

end StrengthenedOscillatoryCellFrontierInterface

end AttackOnHardyLittlewood
