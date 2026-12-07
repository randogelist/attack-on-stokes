/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

import AttackOnHardyLittlewood.StrengthenedSpine

/-!
# Dyadic analytic frontier for the strengthened Hardy--Littlewood spine

This module refines `WX_TWO_POINT_INPUT` into three independently visible work
obligations:

* affine graph transport;
* one Schatten estimate for every dyadic denominator block;
* summability of the resulting block majorant.

`AX_AHVRPNT` remains the accepted one-point input. Every item prefixed by
`WX_` remains an unresolved work input.
-/

namespace AttackOnHardyLittlewood

/-- A dyadic conductor or denominator block, indexed by its exponent. -/
structure DyadicDenominatorBlock where
  level : Nat

/--
The decomposed AHVR frontier beneath `StrengthenedAHVRInterface`.

Summability is kept separate from the individual block estimates so that a
family of finite estimates cannot be mistaken for a convergent tail theorem.
-/
structure StrengthenedDyadicFrontierInterface
    (statements : StrengthenedStatements) where
  AX_AHVRPNT : Prop
  WX_GRAPH_TRANSPORT : PrimitiveAffinePair → Prop
  WX_BLOCK_SCHATTEN :
    PrimitiveAffinePair → DyadicDenominatorBlock → Prop
  WX_SUMMABLE_SCHATTEN_MAJORANT : PrimitiveAffinePair → Prop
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
      (∀ block, WX_BLOCK_SCHATTEN pair block) →
      WX_SUMMABLE_SCHATTEN_MAJORANT pair →
      statements.graphTensorRealization pair →
      statements.summableSchattenDecay pair

/-- The three work inputs required for one admitted affine pair. -/
structure StrengthenedPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedDyadicFrontierInterface statements)
    (pair : PrimitiveAffinePair) : Prop where
  WX_GRAPH_TRANSPORT_closed : interface.WX_GRAPH_TRANSPORT pair
  WX_BLOCK_SCHATTEN_closed :
    ∀ block, interface.WX_BLOCK_SCHATTEN pair block
  WX_SUMMABLE_SCHATTEN_MAJORANT_closed :
    interface.WX_SUMMABLE_SCHATTEN_MAJORANT pair

/-- Work inputs for every pair in an ordered finite registry. -/
def AllStrengthenedPairWorkInputs
    {statements : StrengthenedStatements}
    (interface : StrengthenedDyadicFrontierInterface statements) :
    List PrimitiveAffinePair → Prop
  | [] => True
  | pair :: rest =>
      StrengthenedPairWorkInputs interface pair ∧
        AllStrengthenedPairWorkInputs interface rest

namespace StrengthenedDyadicFrontierInterface

/-- Forget the internal dyadic decomposition after all work inputs are present. -/
def toStrengthenedAHVRInterface
    {statements : StrengthenedStatements}
    (interface : StrengthenedDyadicFrontierInterface statements) :
    StrengthenedAHVRInterface statements where
  AX_AHVRPNT := interface.AX_AHVRPNT
  WX_TWO_POINT_INPUT := fun pair => StrengthenedPairWorkInputs interface pair
  fixedDenominatorClosure := interface.fixedDenominatorClosure
  graphTensorClosure := by
    intro pair hAX inputs
    exact interface.graphTensorClosure pair hAX
      inputs.WX_GRAPH_TRANSPORT_closed
  schattenClosure := by
    intro pair hAX inputs hGraph
    exact interface.summableSchattenClosure pair hAX
      inputs.WX_GRAPH_TRANSPORT_closed
      inputs.WX_BLOCK_SCHATTEN_closed
      inputs.WX_SUMMABLE_SCHATTEN_MAJORANT_closed hGraph

/-- Registry-level conversion to the AX/WX interface. -/
theorem allWXTwoPointInputsOfDyadic
    {statements : StrengthenedStatements}
    (interface : StrengthenedDyadicFrontierInterface statements) :
    ∀ registry,
      AllStrengthenedPairWorkInputs interface registry →
      StrengthenedAHVRInterface.AllWXTwoPointInputs
        interface.toStrengthenedAHVRInterface registry := by
  intro registry
  induction registry with
  | nil =>
      intro _
      trivial
  | cons pair rest ih =>
      intro hInputs
      change
        StrengthenedPairWorkInputs interface pair ∧
          AllStrengthenedPairWorkInputs interface rest at hInputs
      change
        StrengthenedPairWorkInputs interface pair ∧
          StrengthenedAHVRInterface.AllWXTwoPointInputs
            interface.toStrengthenedAHVRInterface rest
      exact ⟨hInputs.1, ih hInputs.2⟩

/-- Compatibility name for the pre-convention registry theorem. -/
theorem allTwoPointInputsOfDyadic
    {statements : StrengthenedStatements}
    (interface : StrengthenedDyadicFrontierInterface statements) :
    ∀ registry,
      AllStrengthenedPairWorkInputs interface registry →
      StrengthenedAHVRInterface.AllTwoPointInputs
        interface.toStrengthenedAHVRInterface registry :=
  interface.allWXTwoPointInputsOfDyadic

end StrengthenedDyadicFrontierInterface

end AttackOnHardyLittlewood
