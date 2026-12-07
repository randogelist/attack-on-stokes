/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedKernelEnergyFrontier

/-!
# Affine large-sieve frontier

The centered off-diagonal kernel energy is reduced to a spectral expansion,
a one-point frequency-packing estimate, and a genuinely two-point affine
large-sieve inequality on each dyadic denominator block.

The spectral expansion and frequency packing are theoremic outputs of the
accepted one-point input and graph transport.  The remaining work inputs are:

* affine graph transport;
* one affine large-sieve estimate per dyadic block;
* a global decay margin for the block estimates.
-/

namespace AttackOnHardyLittlewood

/--
Lower interface in which off-diagonal energy is reconstructed from an affine
large-sieve estimate.
-/
structure StrengthenedLargeSieveFrontierInterface
    (statements : StrengthenedStatements) where
  AX_AHVRPNT : Prop
  WX_GRAPH_TRANSPORT : PrimitiveAffinePair → Prop
  WX_BLOCK_AFFINE_LARGE_SIEVE :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  WX_LARGE_SIEVE_DECAY_MARGIN : PrimitiveAffinePair → Prop
  blockKernelRealization :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  blockSpectralExpansion :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  blockFrequencyPacking :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  blockOffDiagonalEnergyDecay :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  offDiagonalDecayMargin : PrimitiveAffinePair → Prop
  blockDiagonalEnergyControl :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  blockHilbertSchmidtDecay :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  hilbertSchmidtDecayMargin : PrimitiveAffinePair → Prop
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
  kernelRealizationClosure :
    ∀ pair block,
      AX_AHVRPNT →
      WX_GRAPH_TRANSPORT pair →
      blockKernelRealization pair block
  spectralExpansionClosure :
    ∀ pair block,
      AX_AHVRPNT →
      blockKernelRealization pair block →
      blockSpectralExpansion pair block
  frequencyPackingClosure :
    ∀ pair block,
      AX_AHVRPNT →
      blockSpectralExpansion pair block →
      blockFrequencyPacking pair block
  offDiagonalEnergyClosure :
    ∀ pair block,
      blockSpectralExpansion pair block →
      blockFrequencyPacking pair block →
      WX_BLOCK_AFFINE_LARGE_SIEVE pair block →
      blockOffDiagonalEnergyDecay pair block
  offDiagonalMarginClosure :
    ∀ pair,
      (∀ block, WX_BLOCK_AFFINE_LARGE_SIEVE pair block) →
      WX_LARGE_SIEVE_DECAY_MARGIN pair →
      offDiagonalDecayMargin pair
  diagonalEnergyClosure :
    ∀ pair block,
      AX_AHVRPNT →
      blockKernelRealization pair block →
      blockDiagonalEnergyControl pair block
  hilbertSchmidtDecayClosure :
    ∀ pair block,
      blockKernelRealization pair block →
      blockDiagonalEnergyControl pair block →
      blockOffDiagonalEnergyDecay pair block →
      blockHilbertSchmidtDecay pair block
  decayMarginClosure :
    ∀ pair,
      (∀ block, blockOffDiagonalEnergyDecay pair block) →
      offDiagonalDecayMargin pair →
      hilbertSchmidtDecayMargin pair
  rankControlClosure :
    ∀ pair block,
      AX_AHVRPNT →
      blockRankControl pair block
  traceDominationClosure :
    ∀ pair block,
      blockRankControl pair block →
      blockHilbertSchmidtDecay pair block →
      blockTraceDomination pair block
  tailSummabilityClosure :
    ∀ pair,
      (∀ block, blockRankControl pair block) →
      (∀ block, blockHilbertSchmidtDecay pair block) →
      (∀ block, blockTraceDomination pair block) →
      hilbertSchmidtDecayMargin pair →
      tailSummability pair
  summableSchattenClosure :
    ∀ pair,
      AX_AHVRPNT →
      WX_GRAPH_TRANSPORT pair →
      (∀ block, blockRankControl pair block) →
      (∀ block, blockHilbertSchmidtDecay pair block) →
      (∀ block, blockTraceDomination pair block) →
      tailSummability pair →
      statements.graphTensorRealization pair →
      statements.summableSchattenDecay pair

/-- The irreducible large-sieve work packet for one affine pair. -/
structure StrengthenedLargeSievePairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedLargeSieveFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed : interface.WX_GRAPH_TRANSPORT pair
  WX_BLOCK_AFFINE_LARGE_SIEVE_closed :
    ∀ block, interface.WX_BLOCK_AFFINE_LARGE_SIEVE pair block
  WX_LARGE_SIEVE_DECAY_MARGIN_closed :
    interface.WX_LARGE_SIEVE_DECAY_MARGIN pair

/-- Large-sieve work packets for an ordered finite registry. -/
def AllStrengthenedLargeSievePairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedLargeSieveFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedLargeSievePairWorkInputs interface pair ∧
        AllStrengthenedLargeSievePairWorkInputs interface rest

namespace StrengthenedLargeSieveFrontierInterface

/-- Forget the spectral large-sieve decomposition after deriving energy decay. -/
def toKernelEnergyFrontierInterface
    {statements : StrengthenedStatements}
    (interface : StrengthenedLargeSieveFrontierInterface statements) :
    StrengthenedKernelEnergyFrontierInterface statements where
  AX_AHVRPNT := interface.AX_AHVRPNT
  WX_GRAPH_TRANSPORT := interface.WX_GRAPH_TRANSPORT
  WX_BLOCK_OFFDIAGONAL_ENERGY_DECAY := interface.blockOffDiagonalEnergyDecay
  WX_OFFDIAGONAL_DECAY_MARGIN := interface.offDiagonalDecayMargin
  blockKernelRealization := interface.blockKernelRealization
  blockDiagonalEnergyControl := interface.blockDiagonalEnergyControl
  blockHilbertSchmidtDecay := interface.blockHilbertSchmidtDecay
  hilbertSchmidtDecayMargin := interface.hilbertSchmidtDecayMargin
  blockRankControl := interface.blockRankControl
  blockTraceDomination := interface.blockTraceDomination
  tailSummability := interface.tailSummability
  fixedDenominatorClosure := interface.fixedDenominatorClosure
  graphTensorClosure := interface.graphTensorClosure
  kernelRealizationClosure := interface.kernelRealizationClosure
  diagonalEnergyClosure := interface.diagonalEnergyClosure
  hilbertSchmidtDecayClosure := interface.hilbertSchmidtDecayClosure
  decayMarginClosure := interface.decayMarginClosure
  rankControlClosure := interface.rankControlClosure
  traceDominationClosure := interface.traceDominationClosure
  tailSummabilityClosure := interface.tailSummabilityClosure
  summableSchattenClosure := interface.summableSchattenClosure

/-- Derive the kernel-energy packet from affine large-sieve inputs. -/
theorem pairWorkInputsToKernelEnergy
    {statements : StrengthenedStatements}
    (interface : StrengthenedLargeSieveFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (hAX : interface.AX_AHVRPNT)
    (inputs : StrengthenedLargeSievePairWorkInputs interface pair) :
    StrengthenedKernelEnergyPairWorkInputs
      interface.toKernelEnergyFrontierInterface pair := by
  let hKernel : ∀ block, interface.blockKernelRealization pair block :=
    fun block => interface.kernelRealizationClosure pair block hAX
      inputs.WX_GRAPH_TRANSPORT_closed
  let hSpectral : ∀ block, interface.blockSpectralExpansion pair block :=
    fun block => interface.spectralExpansionClosure pair block hAX
      (hKernel block)
  let hPacking : ∀ block, interface.blockFrequencyPacking pair block :=
    fun block => interface.frequencyPackingClosure pair block hAX
      (hSpectral block)
  let hLargeSieve : ∀ block,
      interface.WX_BLOCK_AFFINE_LARGE_SIEVE pair block :=
    inputs.WX_BLOCK_AFFINE_LARGE_SIEVE_closed
  let hEnergy : ∀ block,
      interface.blockOffDiagonalEnergyDecay pair block :=
    fun block => interface.offDiagonalEnergyClosure pair block
      (hSpectral block) (hPacking block) (hLargeSieve block)
  have hMargin : interface.offDiagonalDecayMargin pair :=
    interface.offDiagonalMarginClosure pair hLargeSieve
      inputs.WX_LARGE_SIEVE_DECAY_MARGIN_closed
  exact
    { WX_GRAPH_TRANSPORT_closed := inputs.WX_GRAPH_TRANSPORT_closed
      WX_BLOCK_OFFDIAGONAL_ENERGY_DECAY_closed := hEnergy
      WX_OFFDIAGONAL_DECAY_MARGIN_closed := hMargin }

/-- Convert a finite registry of large-sieve packets to kernel-energy packets. -/
theorem allKernelEnergyWorkInputsOfLargeSieve
    {statements : StrengthenedStatements}
    (interface : StrengthenedLargeSieveFrontierInterface statements)
    (hAX : interface.AX_AHVRPNT) :
    ∀ registry,
      AllStrengthenedLargeSievePairWorkInputs interface registry →
      AllStrengthenedKernelEnergyPairWorkInputs
        interface.toKernelEnergyFrontierInterface registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedLargeSievePairWorkInputs interface pair ∧
          AllStrengthenedLargeSievePairWorkInputs interface rest at hInputs
      change
        StrengthenedKernelEnergyPairWorkInputs
            interface.toKernelEnergyFrontierInterface pair ∧
          AllStrengthenedKernelEnergyPairWorkInputs
            interface.toKernelEnergyFrontierInterface rest
      exact
        ⟨interface.pairWorkInputsToKernelEnergy pair hAX hInputs.1,
          ih hInputs.2⟩

end StrengthenedLargeSieveFrontierInterface

end AttackOnHardyLittlewood
