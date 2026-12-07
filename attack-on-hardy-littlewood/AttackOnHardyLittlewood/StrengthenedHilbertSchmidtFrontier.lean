/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedSchattenFrontier

/-!
# Hilbert--Schmidt decay frontier

This module separates the genuinely analytic block estimate from two standard
operator-theoretic closures.  Rank control is derived from the accepted
one-point input, trace domination is derived from rank plus Hilbert--Schmidt
control, and tail summability is derived once a global decay margin is supplied.

The remaining WX inputs are therefore graph transport, one Hilbert--Schmidt
decay statement per dyadic block, and a decay-margin statement for the pair.
-/

namespace AttackOnHardyLittlewood

/--
Lower frontier in which rank, trace, and tail propositions are theoremic
outputs, while graph transport and Hilbert--Schmidt decay remain WX inputs.
-/
structure StrengthenedHilbertSchmidtFrontierInterface
    (statements : StrengthenedStatements) where
  AX_AHVRPNT : Prop
  WX_GRAPH_TRANSPORT : PrimitiveAffinePair → Prop
  WX_BLOCK_HILBERT_SCHMIDT_DECAY :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  WX_DECAY_MARGIN : PrimitiveAffinePair → Prop
  blockRankControl :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  blockTraceDomination :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  tailSummability : PrimitiveAffinePair → Prop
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
  rankControlClosure :
    ∀ pair block,
      AX_AHVRPNT →
      blockRankControl pair block
  traceDominationClosure :
    ∀ pair block,
      blockRankControl pair block →
      WX_BLOCK_HILBERT_SCHMIDT_DECAY pair block →
      blockTraceDomination pair block
  tailSummabilityClosure :
    ∀ pair,
      (∀ block, blockRankControl pair block) →
      (∀ block, WX_BLOCK_HILBERT_SCHMIDT_DECAY pair block) →
      (∀ block, blockTraceDomination pair block) →
      WX_DECAY_MARGIN pair →
      tailSummability pair
  summableSchattenClosure :
    ∀ pair,
      AX_AHVRPNT →
      WX_GRAPH_TRANSPORT pair →
      (∀ block, blockRankControl pair block) →
      (∀ block, WX_BLOCK_HILBERT_SCHMIDT_DECAY pair block) →
      (∀ block, blockTraceDomination pair block) →
      tailSummability pair →
      statements.graphTensorRealization pair →
      statements.summableSchattenDecay pair

/-- The irreducible WX packet for one affine pair at this frontier. -/
structure StrengthenedHilbertSchmidtPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedHilbertSchmidtFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed : interface.WX_GRAPH_TRANSPORT pair
  WX_BLOCK_HILBERT_SCHMIDT_DECAY_closed :
    ∀ block, interface.WX_BLOCK_HILBERT_SCHMIDT_DECAY pair block
  WX_DECAY_MARGIN_closed : interface.WX_DECAY_MARGIN pair

/-- Hilbert--Schmidt work packets for an ordered finite registry. -/
def AllStrengthenedHilbertSchmidtPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedHilbertSchmidtFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedHilbertSchmidtPairWorkInputs interface pair ∧
        AllStrengthenedHilbertSchmidtPairWorkInputs interface rest

namespace StrengthenedHilbertSchmidtFrontierInterface

/-- Forget the derivation of rank, trace, and tail after packaging the outputs. -/
def toSchattenFrontierInterface
    {statements : StrengthenedStatements}
    (interface : StrengthenedHilbertSchmidtFrontierInterface statements) :
    StrengthenedSchattenFrontierInterface statements where
  AX_AHVRPNT := interface.AX_AHVRPNT
  WX_GRAPH_TRANSPORT := interface.WX_GRAPH_TRANSPORT
  WX_BLOCK_RANK_CONTROL := interface.blockRankControl
  WX_BLOCK_HILBERT_SCHMIDT := interface.WX_BLOCK_HILBERT_SCHMIDT_DECAY
  WX_BLOCK_TRACE_DOMINATION := interface.blockTraceDomination
  WX_TAIL_SUMMABILITY := interface.tailSummability
  fixedDenominatorClosure := interface.fixedDenominatorClosure
  graphTensorClosure := interface.graphTensorClosure
  summableSchattenClosure := interface.summableSchattenClosure

/-- Derive the full Schatten packet from AX_AHVRPNT and the reduced WX packet. -/
theorem pairWorkInputsToSchatten
    {statements : StrengthenedStatements}
    (interface : StrengthenedHilbertSchmidtFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (hAX : interface.AX_AHVRPNT)
    (inputs : StrengthenedHilbertSchmidtPairWorkInputs interface pair) :
    StrengthenedSchattenPairWorkInputs
      interface.toSchattenFrontierInterface pair := by
  let hRank : ∀ block, interface.blockRankControl pair block :=
    fun block => interface.rankControlClosure pair block hAX
  let hHS : ∀ block,
      interface.WX_BLOCK_HILBERT_SCHMIDT_DECAY pair block :=
    inputs.WX_BLOCK_HILBERT_SCHMIDT_DECAY_closed
  let hTrace : ∀ block, interface.blockTraceDomination pair block :=
    fun block => interface.traceDominationClosure pair block
      (hRank block) (hHS block)
  have hTail : interface.tailSummability pair :=
    interface.tailSummabilityClosure pair hRank hHS hTrace
      inputs.WX_DECAY_MARGIN_closed
  exact
    { WX_GRAPH_TRANSPORT_closed := inputs.WX_GRAPH_TRANSPORT_closed
      WX_BLOCK_INPUTS_closed := fun block =>
        { WX_BLOCK_RANK_CONTROL_closed := hRank block
          WX_BLOCK_HILBERT_SCHMIDT_closed := hHS block
          WX_BLOCK_TRACE_DOMINATION_closed := hTrace block }
      WX_TAIL_SUMMABILITY_closed := hTail }

/-- Convert a finite registry of reduced packets to full Schatten packets. -/
theorem allSchattenWorkInputsOfHilbertSchmidt
    {statements : StrengthenedStatements}
    (interface : StrengthenedHilbertSchmidtFrontierInterface statements)
    (hAX : interface.AX_AHVRPNT) :
    ∀ registry,
      AllStrengthenedHilbertSchmidtPairWorkInputs interface registry →
      AllStrengthenedSchattenPairWorkInputs
        interface.toSchattenFrontierInterface registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedHilbertSchmidtPairWorkInputs interface pair ∧
          AllStrengthenedHilbertSchmidtPairWorkInputs interface rest at hInputs
      change
        StrengthenedSchattenPairWorkInputs
            interface.toSchattenFrontierInterface pair ∧
          AllStrengthenedSchattenPairWorkInputs
            interface.toSchattenFrontierInterface rest
      exact
        ⟨interface.pairWorkInputsToSchatten pair hAX hInputs.1,
          ih hInputs.2⟩

end StrengthenedHilbertSchmidtFrontierInterface

end AttackOnHardyLittlewood
