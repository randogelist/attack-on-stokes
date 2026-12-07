/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedHilbertSchmidtFrontier

/-!
# Kernel-energy frontier beneath Hilbert--Schmidt decay

This module lowers the blockwise Hilbert--Schmidt input to an exact kernel
realization, a one-point diagonal-energy estimate, and a genuinely two-point
off-diagonal energy estimate.

The kernel realization and diagonal control are theoremic outputs.  The
remaining work inputs are:

* affine graph transport;
* centered off-diagonal energy decay in every dyadic block;
* a global exponent margin sufficient for summability.

No analytic estimate is asserted by defining this interface.
-/

namespace AttackOnHardyLittlewood

/--
Lower interface in which Hilbert--Schmidt decay is reconstructed from a
kernel square-sum decomposition.
-/
structure StrengthenedKernelEnergyFrontierInterface
    (statements : StrengthenedStatements) where
  AX_AHVRPNT : Prop
  WX_GRAPH_TRANSPORT : PrimitiveAffinePair → Prop
  WX_BLOCK_OFFDIAGONAL_ENERGY_DECAY :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  WX_OFFDIAGONAL_DECAY_MARGIN : PrimitiveAffinePair → Prop
  blockKernelRealization :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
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
  diagonalEnergyClosure :
    ∀ pair block,
      AX_AHVRPNT →
      blockKernelRealization pair block →
      blockDiagonalEnergyControl pair block
  hilbertSchmidtDecayClosure :
    ∀ pair block,
      blockKernelRealization pair block →
      blockDiagonalEnergyControl pair block →
      WX_BLOCK_OFFDIAGONAL_ENERGY_DECAY pair block →
      blockHilbertSchmidtDecay pair block
  decayMarginClosure :
    ∀ pair,
      (∀ block, WX_BLOCK_OFFDIAGONAL_ENERGY_DECAY pair block) →
      WX_OFFDIAGONAL_DECAY_MARGIN pair →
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

/-- The irreducible work packet for one pair at the kernel-energy frontier. -/
structure StrengthenedKernelEnergyPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedKernelEnergyFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed : interface.WX_GRAPH_TRANSPORT pair
  WX_BLOCK_OFFDIAGONAL_ENERGY_DECAY_closed :
    ∀ block, interface.WX_BLOCK_OFFDIAGONAL_ENERGY_DECAY pair block
  WX_OFFDIAGONAL_DECAY_MARGIN_closed :
    interface.WX_OFFDIAGONAL_DECAY_MARGIN pair

/-- Kernel-energy work packets for an ordered finite registry. -/
def AllStrengthenedKernelEnergyPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedKernelEnergyFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedKernelEnergyPairWorkInputs interface pair ∧
        AllStrengthenedKernelEnergyPairWorkInputs interface rest

namespace StrengthenedKernelEnergyFrontierInterface

/-- Forget the kernel decomposition after deriving Hilbert--Schmidt decay. -/
def toHilbertSchmidtFrontierInterface
    {statements : StrengthenedStatements}
    (interface : StrengthenedKernelEnergyFrontierInterface statements) :
    StrengthenedHilbertSchmidtFrontierInterface statements where
  AX_AHVRPNT := interface.AX_AHVRPNT
  WX_GRAPH_TRANSPORT := interface.WX_GRAPH_TRANSPORT
  WX_BLOCK_HILBERT_SCHMIDT_DECAY := interface.blockHilbertSchmidtDecay
  WX_DECAY_MARGIN := interface.hilbertSchmidtDecayMargin
  blockRankControl := interface.blockRankControl
  blockTraceDomination := interface.blockTraceDomination
  tailSummability := interface.tailSummability
  fixedDenominatorClosure := interface.fixedDenominatorClosure
  graphTensorClosure := interface.graphTensorClosure
  rankControlClosure := interface.rankControlClosure
  traceDominationClosure := interface.traceDominationClosure
  tailSummabilityClosure := interface.tailSummabilityClosure
  summableSchattenClosure := interface.summableSchattenClosure

/-- Derive the reduced Hilbert--Schmidt packet from kernel-energy inputs. -/
theorem pairWorkInputsToHilbertSchmidt
    {statements : StrengthenedStatements}
    (interface : StrengthenedKernelEnergyFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (hAX : interface.AX_AHVRPNT)
    (inputs : StrengthenedKernelEnergyPairWorkInputs interface pair) :
    StrengthenedHilbertSchmidtPairWorkInputs
      interface.toHilbertSchmidtFrontierInterface pair := by
  let hKernel : ∀ block, interface.blockKernelRealization pair block :=
    fun block => interface.kernelRealizationClosure pair block hAX
      inputs.WX_GRAPH_TRANSPORT_closed
  let hDiagonal : ∀ block,
      interface.blockDiagonalEnergyControl pair block :=
    fun block => interface.diagonalEnergyClosure pair block hAX (hKernel block)
  let hOffDiagonal : ∀ block,
      interface.WX_BLOCK_OFFDIAGONAL_ENERGY_DECAY pair block :=
    inputs.WX_BLOCK_OFFDIAGONAL_ENERGY_DECAY_closed
  let hHilbertSchmidt : ∀ block,
      interface.blockHilbertSchmidtDecay pair block :=
    fun block => interface.hilbertSchmidtDecayClosure pair block
      (hKernel block) (hDiagonal block) (hOffDiagonal block)
  have hMargin : interface.hilbertSchmidtDecayMargin pair :=
    interface.decayMarginClosure pair hOffDiagonal
      inputs.WX_OFFDIAGONAL_DECAY_MARGIN_closed
  exact
    { WX_GRAPH_TRANSPORT_closed := inputs.WX_GRAPH_TRANSPORT_closed
      WX_BLOCK_HILBERT_SCHMIDT_DECAY_closed := hHilbertSchmidt
      WX_DECAY_MARGIN_closed := hMargin }

/-- Convert a finite registry of kernel-energy packets to Hilbert--Schmidt packets. -/
theorem allHilbertSchmidtWorkInputsOfKernelEnergy
    {statements : StrengthenedStatements}
    (interface : StrengthenedKernelEnergyFrontierInterface statements)
    (hAX : interface.AX_AHVRPNT) :
    ∀ registry,
      AllStrengthenedKernelEnergyPairWorkInputs interface registry →
      AllStrengthenedHilbertSchmidtPairWorkInputs
        interface.toHilbertSchmidtFrontierInterface registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedKernelEnergyPairWorkInputs interface pair ∧
          AllStrengthenedKernelEnergyPairWorkInputs interface rest at hInputs
      change
        StrengthenedHilbertSchmidtPairWorkInputs
            interface.toHilbertSchmidtFrontierInterface pair ∧
          AllStrengthenedHilbertSchmidtPairWorkInputs
            interface.toHilbertSchmidtFrontierInterface rest
      exact
        ⟨interface.pairWorkInputsToHilbertSchmidt pair hAX hInputs.1,
          ih hInputs.2⟩

end StrengthenedKernelEnergyFrontierInterface

end AttackOnHardyLittlewood
