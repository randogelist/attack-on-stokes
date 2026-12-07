/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedBilinearOperatorFrontier

/-!
# Gram-matrix frontier beneath bilinear operator decay

The normalized Type-II operator estimate is reduced to its `K K*` Gram matrix.
Kernel realization, diagonal Gram control, and the Schur conversion are
provider outputs.  The remaining binary work input is off-diagonal Gram decay
on each dyadic block, together with a global decay margin.
-/

namespace AttackOnHardyLittlewood

/-- Interface lowering block operator decay to off-diagonal Gram decay. -/
structure StrengthenedGramMatrixFrontierInterface
    (statements : StrengthenedStatements) where
  downstream : StrengthenedBilinearOperatorFrontierInterface statements
  WX_BLOCK_OFFDIAGONAL_GRAM_DECAY :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  WX_GRAM_DECAY_MARGIN : PrimitiveAffinePair → Prop
  blockGramRealization :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  blockDiagonalGramControl :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  blockSchurControl :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  gramRealizationClosure :
    ∀ pair block,
      downstream.downstream.downstream.AX_AHVRPNT →
      downstream.downstream.downstream.WX_GRAPH_TRANSPORT pair →
      downstream.blockTypeIIKernelRealization pair block →
      blockGramRealization pair block
  diagonalGramClosure :
    ∀ pair block,
      downstream.downstream.downstream.AX_AHVRPNT →
      blockGramRealization pair block →
      blockDiagonalGramControl pair block
  schurControlClosure :
    ∀ pair block,
      blockGramRealization pair block →
      blockDiagonalGramControl pair block →
      WX_BLOCK_OFFDIAGONAL_GRAM_DECAY pair block →
      blockSchurControl pair block
  bilinearOperatorDecayClosure :
    ∀ pair block,
      downstream.blockTypeIIKernelRealization pair block →
      downstream.blockCoefficientNormalization pair block →
      blockGramRealization pair block →
      blockSchurControl pair block →
      downstream.WX_BLOCK_BILINEAR_OPERATOR_DECAY pair block
  operatorMarginClosure :
    ∀ pair,
      (∀ block, WX_BLOCK_OFFDIAGONAL_GRAM_DECAY pair block) →
      WX_GRAM_DECAY_MARGIN pair →
      downstream.WX_BILINEAR_OPERATOR_DECAY_MARGIN pair

/-- The irreducible Gram-decay packet for one affine pair. -/
structure StrengthenedGramMatrixPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedGramMatrixFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed :
    interface.downstream.downstream.downstream.WX_GRAPH_TRANSPORT pair
  WX_BLOCK_OFFDIAGONAL_GRAM_DECAY_closed :
    ∀ block, interface.WX_BLOCK_OFFDIAGONAL_GRAM_DECAY pair block
  WX_GRAM_DECAY_MARGIN_closed : interface.WX_GRAM_DECAY_MARGIN pair

/-- Gram-matrix work packets for an ordered finite registry. -/
def AllStrengthenedGramMatrixPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedGramMatrixFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedGramMatrixPairWorkInputs interface pair ∧
        AllStrengthenedGramMatrixPairWorkInputs interface rest

namespace StrengthenedGramMatrixFrontierInterface

/-- Derive normalized bilinear operator decay from off-diagonal Gram decay. -/
theorem pairWorkInputsToBilinearOperator
    {statements : StrengthenedStatements}
    (interface : StrengthenedGramMatrixFrontierInterface statements)
    (pair : PrimitiveAffinePair)
    (hAX : interface.downstream.downstream.downstream.AX_AHVRPNT)
    (inputs : StrengthenedGramMatrixPairWorkInputs interface pair) :
    StrengthenedBilinearOperatorPairWorkInputs interface.downstream pair := by
  let hDecomposition : ∀ block,
      interface.downstream.downstream.blockVaughanDecomposition pair block :=
    fun block =>
      interface.downstream.downstream.vaughanDecompositionClosure pair block hAX
        inputs.WX_GRAPH_TRANSPORT_closed
  let hKernel : ∀ block,
      interface.downstream.blockTypeIIKernelRealization pair block :=
    fun block => interface.downstream.typeIIKernelRealizationClosure pair block
      hAX inputs.WX_GRAPH_TRANSPORT_closed (hDecomposition block)
  let hNormalization : ∀ block,
      interface.downstream.blockCoefficientNormalization pair block :=
    fun block => interface.downstream.coefficientNormalizationClosure pair block
      hAX (hDecomposition block)
  let hGram : ∀ block, interface.blockGramRealization pair block :=
    fun block => interface.gramRealizationClosure pair block hAX
      inputs.WX_GRAPH_TRANSPORT_closed (hKernel block)
  let hDiagonal : ∀ block,
      interface.blockDiagonalGramControl pair block :=
    fun block => interface.diagonalGramClosure pair block hAX (hGram block)
  let hOffDiagonal : ∀ block,
      interface.WX_BLOCK_OFFDIAGONAL_GRAM_DECAY pair block :=
    inputs.WX_BLOCK_OFFDIAGONAL_GRAM_DECAY_closed
  let hSchur : ∀ block, interface.blockSchurControl pair block :=
    fun block => interface.schurControlClosure pair block (hGram block)
      (hDiagonal block) (hOffDiagonal block)
  let hOperator : ∀ block,
      interface.downstream.WX_BLOCK_BILINEAR_OPERATOR_DECAY pair block :=
    fun block => interface.bilinearOperatorDecayClosure pair block
      (hKernel block) (hNormalization block) (hGram block) (hSchur block)
  have hMargin :
      interface.downstream.WX_BILINEAR_OPERATOR_DECAY_MARGIN pair :=
    interface.operatorMarginClosure pair hOffDiagonal
      inputs.WX_GRAM_DECAY_MARGIN_closed
  exact
    { WX_GRAPH_TRANSPORT_closed := inputs.WX_GRAPH_TRANSPORT_closed
      WX_BLOCK_BILINEAR_OPERATOR_DECAY_closed := hOperator
      WX_BILINEAR_OPERATOR_DECAY_MARGIN_closed := hMargin }

/-- Convert a finite registry of Gram packets to bilinear-operator packets. -/
theorem allBilinearOperatorWorkInputsOfGramMatrix
    {statements : StrengthenedStatements}
    (interface : StrengthenedGramMatrixFrontierInterface statements)
    (hAX : interface.downstream.downstream.downstream.AX_AHVRPNT) :
    ∀ registry,
      AllStrengthenedGramMatrixPairWorkInputs interface registry →
      AllStrengthenedBilinearOperatorPairWorkInputs
        interface.downstream registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedGramMatrixPairWorkInputs interface pair ∧
          AllStrengthenedGramMatrixPairWorkInputs interface rest at hInputs
      change
        StrengthenedBilinearOperatorPairWorkInputs interface.downstream pair ∧
          AllStrengthenedBilinearOperatorPairWorkInputs
            interface.downstream rest
      exact
        ⟨interface.pairWorkInputsToBilinearOperator pair hAX hInputs.1,
          ih hInputs.2⟩

end StrengthenedGramMatrixFrontierInterface

end AttackOnHardyLittlewood
