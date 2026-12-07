/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedGramMatrixFrontier

/-!
# Entrywise Gram frontier

The blockwise off-diagonal Gram estimate is lowered to estimates for individual
off-diagonal Gram cells plus a summable row-majorant margin. Gram realization,
entry realization, and cell packing are theoremic outputs.

The remaining binary work inputs are:

* affine graph transport;
* one Gram-entry decay statement for every off-diagonal cell in every block;
* a global entry-decay margin for the affine pair.
-/

namespace AttackOnHardyLittlewood

/-- An abstract off-diagonal cell of a block Gram matrix. -/
structure GramOffDiagonalCell where
  row : Nat
  column : Nat
  offDiagonal : row ≠ column

/-- Interface lowering block Gram decay to entrywise decay and row summation. -/
structure StrengthenedGramEntryFrontierInterface
    (statements : StrengthenedStatements) where
  downstream : StrengthenedGramMatrixFrontierInterface statements
  WX_CELL_GRAM_ENTRY_DECAY :
    PrimitiveAffinePair → DyadicDenominatorBlock → GramOffDiagonalCell → Prop
  WX_ENTRY_DECAY_MARGIN : PrimitiveAffinePair → Prop
  blockGramEntryRealization :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  blockCellPacking :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  gramEntryRealizationClosure :
    ∀ pair block,
      downstream.downstream.downstream.downstream.AX_AHVRPNT →
      downstream.downstream.downstream.downstream.WX_GRAPH_TRANSPORT pair →
      downstream.blockGramRealization pair block →
      blockGramEntryRealization pair block
  cellPackingClosure :
    ∀ pair block,
      downstream.downstream.downstream.downstream.AX_AHVRPNT →
      blockGramEntryRealization pair block →
      blockCellPacking pair block
  offDiagonalGramClosure :
    ∀ pair block,
      blockGramEntryRealization pair block →
      blockCellPacking pair block →
      (∀ cell, WX_CELL_GRAM_ENTRY_DECAY pair block cell) →
      WX_ENTRY_DECAY_MARGIN pair →
      downstream.WX_BLOCK_OFFDIAGONAL_GRAM_DECAY pair block
  gramMarginClosure :
    ∀ pair,
      (∀ block cell, WX_CELL_GRAM_ENTRY_DECAY pair block cell) →
      WX_ENTRY_DECAY_MARGIN pair →
      downstream.WX_GRAM_DECAY_MARGIN pair

/-- The irreducible entrywise Gram work packet for one affine pair. -/
structure StrengthenedGramEntryPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedGramEntryFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed :
    interface.downstream.downstream.downstream.downstream.WX_GRAPH_TRANSPORT pair
  WX_CELL_GRAM_ENTRY_DECAY_closed :
    ∀ block cell, interface.WX_CELL_GRAM_ENTRY_DECAY pair block cell
  WX_ENTRY_DECAY_MARGIN_closed : interface.WX_ENTRY_DECAY_MARGIN pair

/-- Entrywise Gram work packets for an ordered finite registry. -/
def AllStrengthenedGramEntryPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedGramEntryFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedGramEntryPairWorkInputs interface pair ∧
        AllStrengthenedGramEntryPairWorkInputs interface rest

namespace StrengthenedGramEntryFrontierInterface

/-- Derive the block Gram-decay packet from entrywise Gram decay. -/
theorem pairWorkInputsToGramMatrix
    {statements : StrengthenedStatements}
    (interface : StrengthenedGramEntryFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (hAX : interface.downstream.downstream.downstream.downstream.AX_AHVRPNT)
    (inputs : StrengthenedGramEntryPairWorkInputs interface pair) :
    StrengthenedGramMatrixPairWorkInputs interface.downstream pair := by
  let hDecomposition : ∀ block,
      interface.downstream.downstream.downstream.blockVaughanDecomposition
        pair block :=
    fun block =>
      interface.downstream.downstream.downstream.vaughanDecompositionClosure
        pair block hAX inputs.WX_GRAPH_TRANSPORT_closed
  let hKernel : ∀ block,
      interface.downstream.downstream.blockTypeIIKernelRealization pair block :=
    fun block =>
      interface.downstream.downstream.typeIIKernelRealizationClosure pair block
        hAX inputs.WX_GRAPH_TRANSPORT_closed (hDecomposition block)
  let hGram : ∀ block,
      interface.downstream.blockGramRealization pair block :=
    fun block => interface.downstream.gramRealizationClosure pair block hAX
      inputs.WX_GRAPH_TRANSPORT_closed (hKernel block)
  let hEntry : ∀ block,
      interface.blockGramEntryRealization pair block :=
    fun block => interface.gramEntryRealizationClosure pair block hAX
      inputs.WX_GRAPH_TRANSPORT_closed (hGram block)
  let hPacking : ∀ block, interface.blockCellPacking pair block :=
    fun block => interface.cellPackingClosure pair block hAX (hEntry block)
  let hCell : ∀ block cell,
      interface.WX_CELL_GRAM_ENTRY_DECAY pair block cell :=
    inputs.WX_CELL_GRAM_ENTRY_DECAY_closed
  let hOffDiagonal : ∀ block,
      interface.downstream.WX_BLOCK_OFFDIAGONAL_GRAM_DECAY pair block :=
    fun block => interface.offDiagonalGramClosure pair block
      (hEntry block) (hPacking block) (hCell block)
      inputs.WX_ENTRY_DECAY_MARGIN_closed
  have hMargin : interface.downstream.WX_GRAM_DECAY_MARGIN pair :=
    interface.gramMarginClosure pair hCell
      inputs.WX_ENTRY_DECAY_MARGIN_closed
  exact
    { WX_GRAPH_TRANSPORT_closed := inputs.WX_GRAPH_TRANSPORT_closed
      WX_BLOCK_OFFDIAGONAL_GRAM_DECAY_closed := hOffDiagonal
      WX_GRAM_DECAY_MARGIN_closed := hMargin }

/-- Convert a finite registry of entrywise packets to block Gram packets. -/
theorem allGramMatrixWorkInputsOfGramEntry
    {statements : StrengthenedStatements}
    (interface : StrengthenedGramEntryFrontierInterface statements)
    (hAX : interface.downstream.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllStrengthenedGramEntryPairWorkInputs interface registry →
      AllStrengthenedGramMatrixPairWorkInputs interface.downstream registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedGramEntryPairWorkInputs interface pair ∧
          AllStrengthenedGramEntryPairWorkInputs interface rest at hInputs
      change
        StrengthenedGramMatrixPairWorkInputs interface.downstream pair ∧
          AllStrengthenedGramMatrixPairWorkInputs interface.downstream rest
      exact
        ⟨interface.pairWorkInputsToGramMatrix pair hAX hInputs.1,
          ih hInputs.2⟩

end StrengthenedGramEntryFrontierInterface

end AttackOnHardyLittlewood
