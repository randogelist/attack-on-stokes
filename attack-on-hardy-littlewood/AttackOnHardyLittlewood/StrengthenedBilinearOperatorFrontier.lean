/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedTypeIIFrontier

/-!
# Bilinear-operator frontier beneath Type-II dispersion

The blockwise Type-II dispersion proposition is lowered to a normalized
bilinear operator estimate. Kernel realization and coefficient normalization
are theoremic outputs of the accepted one-point input, graph transport, and the
Vaughan decomposition. The remaining binary work input is one operator-decay
estimate for each dyadic block, together with a global decay margin.
-/

namespace AttackOnHardyLittlewood

/-- Interface lowering Type-II dispersion to a normalized block operator bound. -/
structure StrengthenedBilinearOperatorFrontierInterface
    (statements : StrengthenedStatements) where
  downstream : StrengthenedTypeIIFrontierInterface statements
  WX_BLOCK_BILINEAR_OPERATOR_DECAY :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  WX_BILINEAR_OPERATOR_DECAY_MARGIN : PrimitiveAffinePair → Prop
  blockTypeIIKernelRealization :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  blockCoefficientNormalization :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  typeIIKernelRealizationClosure :
    ∀ pair block,
      downstream.downstream.AX_AHVRPNT →
      downstream.downstream.WX_GRAPH_TRANSPORT pair →
      downstream.blockVaughanDecomposition pair block →
      blockTypeIIKernelRealization pair block
  coefficientNormalizationClosure :
    ∀ pair block,
      downstream.downstream.AX_AHVRPNT →
      downstream.blockVaughanDecomposition pair block →
      blockCoefficientNormalization pair block
  typeIIDispersionClosure :
    ∀ pair block,
      blockTypeIIKernelRealization pair block →
      blockCoefficientNormalization pair block →
      WX_BLOCK_BILINEAR_OPERATOR_DECAY pair block →
      downstream.WX_BLOCK_TYPE_II_DISPERSION pair block
  typeIIMarginClosure :
    ∀ pair,
      (∀ block, WX_BLOCK_BILINEAR_OPERATOR_DECAY pair block) →
      WX_BILINEAR_OPERATOR_DECAY_MARGIN pair →
      downstream.WX_TYPE_II_DECAY_MARGIN pair

/-- The irreducible normalized bilinear work packet for one affine pair. -/
structure StrengthenedBilinearOperatorPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedBilinearOperatorFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed :
    interface.downstream.downstream.WX_GRAPH_TRANSPORT pair
  WX_BLOCK_BILINEAR_OPERATOR_DECAY_closed :
    ∀ block, interface.WX_BLOCK_BILINEAR_OPERATOR_DECAY pair block
  WX_BILINEAR_OPERATOR_DECAY_MARGIN_closed :
    interface.WX_BILINEAR_OPERATOR_DECAY_MARGIN pair

/-- Bilinear-operator work packets for an ordered finite registry. -/
def AllStrengthenedBilinearOperatorPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedBilinearOperatorFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedBilinearOperatorPairWorkInputs interface pair ∧
        AllStrengthenedBilinearOperatorPairWorkInputs interface rest

namespace StrengthenedBilinearOperatorFrontierInterface

/-- Derive the Type-II work packet from normalized bilinear operator decay. -/
theorem pairWorkInputsToTypeII
    {statements : StrengthenedStatements}
    (interface : StrengthenedBilinearOperatorFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (hAX : interface.downstream.downstream.AX_AHVRPNT)
    (inputs : StrengthenedBilinearOperatorPairWorkInputs interface pair) :
    StrengthenedTypeIIPairWorkInputs interface.downstream pair := by
  let hDecomposition : ∀ block,
      interface.downstream.blockVaughanDecomposition pair block :=
    fun block => interface.downstream.vaughanDecompositionClosure pair block hAX
      inputs.WX_GRAPH_TRANSPORT_closed
  let hKernel : ∀ block,
      interface.blockTypeIIKernelRealization pair block :=
    fun block => interface.typeIIKernelRealizationClosure pair block hAX
      inputs.WX_GRAPH_TRANSPORT_closed (hDecomposition block)
  let hNormalization : ∀ block,
      interface.blockCoefficientNormalization pair block :=
    fun block => interface.coefficientNormalizationClosure pair block hAX
      (hDecomposition block)
  let hOperator : ∀ block,
      interface.WX_BLOCK_BILINEAR_OPERATOR_DECAY pair block :=
    inputs.WX_BLOCK_BILINEAR_OPERATOR_DECAY_closed
  let hTypeII : ∀ block,
      interface.downstream.WX_BLOCK_TYPE_II_DISPERSION pair block :=
    fun block => interface.typeIIDispersionClosure pair block
      (hKernel block) (hNormalization block) (hOperator block)
  have hMargin : interface.downstream.WX_TYPE_II_DECAY_MARGIN pair :=
    interface.typeIIMarginClosure pair hOperator
      inputs.WX_BILINEAR_OPERATOR_DECAY_MARGIN_closed
  exact
    { WX_GRAPH_TRANSPORT_closed := inputs.WX_GRAPH_TRANSPORT_closed
      WX_BLOCK_TYPE_II_DISPERSION_closed := hTypeII
      WX_TYPE_II_DECAY_MARGIN_closed := hMargin }

/-- Convert a finite registry of bilinear packets to Type-II packets. -/
theorem allTypeIIWorkInputsOfBilinearOperator
    {statements : StrengthenedStatements}
    (interface : StrengthenedBilinearOperatorFrontierInterface statements)
    (hAX : interface.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllStrengthenedBilinearOperatorPairWorkInputs interface registry →
      AllStrengthenedTypeIIPairWorkInputs interface.downstream registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedBilinearOperatorPairWorkInputs interface pair ∧
          AllStrengthenedBilinearOperatorPairWorkInputs interface rest at hInputs
      change
        StrengthenedTypeIIPairWorkInputs interface.downstream pair ∧
          AllStrengthenedTypeIIPairWorkInputs interface.downstream rest
      exact
        ⟨interface.pairWorkInputsToTypeII pair hAX hInputs.1,
          ih hInputs.2⟩

end StrengthenedBilinearOperatorFrontierInterface

end AttackOnHardyLittlewood
