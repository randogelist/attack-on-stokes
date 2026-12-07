/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedDyadicFrontier

/-!
# Quantitative block frontier beneath the dyadic Hardy--Littlewood spine

The dyadic proposition `WX_BLOCK_SCHATTEN pair block` is refined into three
independently visible work obligations:

* a rank or effective-dimension bound for the block;
* a Hilbert--Schmidt estimate for the centered block operator;
* a trace-norm domination step converting rank and Hilbert--Schmidt control
  into the block contribution used by the summable tail.

Tail summability remains a fourth independent work obligation.  None of these
propositions is asserted by defining the interface.
-/

namespace AttackOnHardyLittlewood

/--
The lower-level AX/WX interface for one-point input, graph transport, block
operator control, and summability.
-/
structure StrengthenedSchattenFrontierInterface
    (statements : StrengthenedStatements) where
  AX_AHVRPNT : Prop
  WX_GRAPH_TRANSPORT : PrimitiveAffinePair → Prop
  WX_BLOCK_RANK_CONTROL :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  WX_BLOCK_HILBERT_SCHMIDT :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  WX_BLOCK_TRACE_DOMINATION :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  WX_TAIL_SUMMABILITY : PrimitiveAffinePair → Prop
  fixedDenominatorClosure :
    ∀ pair,
      AX_AHVRPNT →
      statements.rationalCharacterBridge pair →
      statements.fixedDenominatorControl pair
  graphTensorClosure :
    ∀ pair,
      AX_AHVRPNT →
      WX_GRAPH_TRANSPORT pair →
      statements.graphTensorRealization pair
  summableSchattenClosure :
    ∀ pair,
      AX_AHVRPNT →
      WX_GRAPH_TRANSPORT pair →
      (∀ block, WX_BLOCK_RANK_CONTROL pair block) →
      (∀ block, WX_BLOCK_HILBERT_SCHMIDT pair block) →
      (∀ block, WX_BLOCK_TRACE_DOMINATION pair block) →
      WX_TAIL_SUMMABILITY pair →
      statements.graphTensorRealization pair →
      statements.summableSchattenDecay pair

/-- Rank, Hilbert--Schmidt, and trace-domination work for one dyadic block. -/
structure StrengthenedSchattenBlockInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedSchattenFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (block : DyadicDenominatorBlock) : Prop where
  WX_BLOCK_RANK_CONTROL_closed :
    interface.WX_BLOCK_RANK_CONTROL pair block
  WX_BLOCK_HILBERT_SCHMIDT_closed :
    interface.WX_BLOCK_HILBERT_SCHMIDT pair block
  WX_BLOCK_TRACE_DOMINATION_closed :
    interface.WX_BLOCK_TRACE_DOMINATION pair block

/-- Complete lower-level work packet for one primitive affine pair. -/
structure StrengthenedSchattenPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedSchattenFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed : interface.WX_GRAPH_TRANSPORT pair
  WX_BLOCK_INPUTS_closed :
    ∀ block, StrengthenedSchattenBlockInputs interface pair block
  WX_TAIL_SUMMABILITY_closed : interface.WX_TAIL_SUMMABILITY pair

/-- Lower-level work packets for every member of an ordered finite registry. -/
def AllStrengthenedSchattenPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedSchattenFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedSchattenPairWorkInputs interface pair ∧
        AllStrengthenedSchattenPairWorkInputs interface rest

namespace StrengthenedSchattenFrontierInterface

/-- Package the lower-level block obligations as the existing dyadic frontier. -/
def toDyadicFrontierInterface
    {statements : StrengthenedStatements}
    (interface : StrengthenedSchattenFrontierInterface statements) :
    StrengthenedDyadicFrontierInterface statements where
  AX_AHVRPNT := interface.AX_AHVRPNT
  WX_GRAPH_TRANSPORT := interface.WX_GRAPH_TRANSPORT
  WX_BLOCK_SCHATTEN := fun pair block =>
    StrengthenedSchattenBlockInputs interface pair block
  WX_SUMMABLE_SCHATTEN_MAJORANT := interface.WX_TAIL_SUMMABILITY
  fixedDenominatorClosure := interface.fixedDenominatorClosure
  graphTensorClosure := interface.graphTensorClosure
  summableSchattenClosure := by
    intro pair hAX hGraph hBlocks hTail hGraphRealization
    exact interface.summableSchattenClosure pair hAX hGraph
      (fun block => (hBlocks block).WX_BLOCK_RANK_CONTROL_closed)
      (fun block => (hBlocks block).WX_BLOCK_HILBERT_SCHMIDT_closed)
      (fun block => (hBlocks block).WX_BLOCK_TRACE_DOMINATION_closed)
      hTail hGraphRealization

/-- Convert one lower-level work packet to the dyadic work packet. -/
theorem pairWorkInputsToDyadic
    {statements : StrengthenedStatements}
    (interface : StrengthenedSchattenFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (inputs : StrengthenedSchattenPairWorkInputs interface pair) :
    StrengthenedPairWorkInputs interface.toDyadicFrontierInterface pair where
  WX_GRAPH_TRANSPORT_closed := inputs.WX_GRAPH_TRANSPORT_closed
  WX_BLOCK_SCHATTEN_closed := inputs.WX_BLOCK_INPUTS_closed
  WX_SUMMABLE_SCHATTEN_MAJORANT_closed := inputs.WX_TAIL_SUMMABILITY_closed

/-- Convert a finite registry of lower-level packets to dyadic packets. -/
theorem allDyadicWorkInputsOfSchatten
    {statements : StrengthenedStatements}
    (interface : StrengthenedSchattenFrontierInterface statements) :
    ∀ registry,
      AllStrengthenedSchattenPairWorkInputs interface registry →
      AllStrengthenedPairWorkInputs
        interface.toDyadicFrontierInterface registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedSchattenPairWorkInputs interface pair ∧
          AllStrengthenedSchattenPairWorkInputs interface rest at hInputs
      change
        StrengthenedPairWorkInputs interface.toDyadicFrontierInterface pair ∧
          AllStrengthenedPairWorkInputs
            interface.toDyadicFrontierInterface rest
      exact
        ⟨interface.pairWorkInputsToDyadic pair hInputs.1,
          ih hInputs.2⟩

end StrengthenedSchattenFrontierInterface

end AttackOnHardyLittlewood
