/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedLargeSieveFrontier

/-!
# Type-II dispersion frontier

The affine large-sieve block estimate is reduced to a Vaughan-style
combinatorial decomposition, a one-point Type-I estimate, and a genuinely
binary Type-II dispersion estimate.

The decomposition and Type-I control are theoremic outputs.  The remaining
work inputs are graph transport, one Type-II estimate for every dyadic block,
and a global Type-II decay margin.
-/

namespace AttackOnHardyLittlewood

/--
Interface lowering the existing large-sieve frontier to Type-II dispersion.
The downstream interface retains all operator, energy, and Hardy--Littlewood
closures already constructed above this layer.
-/
structure StrengthenedTypeIIFrontierInterface
    (statements : StrengthenedStatements) where
  downstream : StrengthenedLargeSieveFrontierInterface statements
  WX_BLOCK_TYPE_II_DISPERSION :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  WX_TYPE_II_DECAY_MARGIN : PrimitiveAffinePair → Prop
  blockVaughanDecomposition :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  blockTypeIControl :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  vaughanDecompositionClosure :
    ∀ pair block,
      downstream.AX_AHVRPNT →
      downstream.WX_GRAPH_TRANSPORT pair →
      blockVaughanDecomposition pair block
  typeIControlClosure :
    ∀ pair block,
      downstream.AX_AHVRPNT →
      blockVaughanDecomposition pair block →
      blockTypeIControl pair block
  affineLargeSieveClosure :
    ∀ pair block,
      blockVaughanDecomposition pair block →
      blockTypeIControl pair block →
      WX_BLOCK_TYPE_II_DISPERSION pair block →
      downstream.WX_BLOCK_AFFINE_LARGE_SIEVE pair block
  largeSieveMarginClosure :
    ∀ pair,
      (∀ block, WX_BLOCK_TYPE_II_DISPERSION pair block) →
      WX_TYPE_II_DECAY_MARGIN pair →
      downstream.WX_LARGE_SIEVE_DECAY_MARGIN pair

/-- The irreducible Type-II work packet for one affine pair. -/
structure StrengthenedTypeIIPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedTypeIIFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed :
    interface.downstream.WX_GRAPH_TRANSPORT pair
  WX_BLOCK_TYPE_II_DISPERSION_closed :
    ∀ block, interface.WX_BLOCK_TYPE_II_DISPERSION pair block
  WX_TYPE_II_DECAY_MARGIN_closed :
    interface.WX_TYPE_II_DECAY_MARGIN pair

/-- Type-II work packets for an ordered finite registry. -/
def AllStrengthenedTypeIIPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedTypeIIFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedTypeIIPairWorkInputs interface pair ∧
        AllStrengthenedTypeIIPairWorkInputs interface rest

namespace StrengthenedTypeIIFrontierInterface

/-- Derive the existing large-sieve work packet from Type-II inputs. -/
theorem pairWorkInputsToLargeSieve
    {statements : StrengthenedStatements}
    (interface : StrengthenedTypeIIFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (hAX : interface.downstream.AX_AHVRPNT)
    (inputs : StrengthenedTypeIIPairWorkInputs interface pair) :
    StrengthenedLargeSievePairWorkInputs interface.downstream pair := by
  let hDecomposition : ∀ block,
      interface.blockVaughanDecomposition pair block :=
    fun block => interface.vaughanDecompositionClosure pair block hAX
      inputs.WX_GRAPH_TRANSPORT_closed
  let hTypeI : ∀ block, interface.blockTypeIControl pair block :=
    fun block => interface.typeIControlClosure pair block hAX
      (hDecomposition block)
  let hTypeII : ∀ block,
      interface.WX_BLOCK_TYPE_II_DISPERSION pair block :=
    inputs.WX_BLOCK_TYPE_II_DISPERSION_closed
  let hLargeSieve : ∀ block,
      interface.downstream.WX_BLOCK_AFFINE_LARGE_SIEVE pair block :=
    fun block => interface.affineLargeSieveClosure pair block
      (hDecomposition block) (hTypeI block) (hTypeII block)
  have hMargin : interface.downstream.WX_LARGE_SIEVE_DECAY_MARGIN pair :=
    interface.largeSieveMarginClosure pair hTypeII
      inputs.WX_TYPE_II_DECAY_MARGIN_closed
  exact
    { WX_GRAPH_TRANSPORT_closed := inputs.WX_GRAPH_TRANSPORT_closed
      WX_BLOCK_AFFINE_LARGE_SIEVE_closed := hLargeSieve
      WX_LARGE_SIEVE_DECAY_MARGIN_closed := hMargin }

/-- Convert a finite registry of Type-II packets to large-sieve packets. -/
theorem allLargeSieveWorkInputsOfTypeII
    {statements : StrengthenedStatements}
    (interface : StrengthenedTypeIIFrontierInterface statements)
    (hAX : interface.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllStrengthenedTypeIIPairWorkInputs interface registry →
      AllStrengthenedLargeSievePairWorkInputs
        interface.downstream registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedTypeIIPairWorkInputs interface pair ∧
          AllStrengthenedTypeIIPairWorkInputs interface rest at hInputs
      change
        StrengthenedLargeSievePairWorkInputs interface.downstream pair ∧
          AllStrengthenedLargeSievePairWorkInputs interface.downstream rest
      exact
        ⟨interface.pairWorkInputsToLargeSieve pair hAX hInputs.1,
          ih hInputs.2⟩

end StrengthenedTypeIIFrontierInterface

end AttackOnHardyLittlewood
