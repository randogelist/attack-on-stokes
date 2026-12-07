import AttackOnHardyLittlewood.PairBridgeFrontier

/-!
# Fixed-gap Hardy--Littlewood conditional formal closure

This module gives the AX/WX conditional result a stable public front door.
`AX_RH` is accepted at A-Tier. `WX_PAIR_LOGDERIV_GRAM`, its decomposed
components, and the still-abstract bridge realization remain work obligations.
Nothing in this module promotes a `WX_*` input to `AX_*`.
-/

namespace AttackOnHardyLittlewood

/--
Complete named inputs for the proposition-level conditional closure.

`WX_PAIR_BRIDGE_SPINE` remains a work input until the literal analytic and
finite bridges are formalized against the actual arithmetic definitions.
-/
structure PairConditionalClosureInputs (statements : PairStatements) where
  AX_RH : statements.riemannHypothesis
  WX_PAIR_LOGDERIV_GRAM : statements.uniformLogDerivativeGram
  WX_PAIR_BRIDGE_SPINE : PairBridgeSpine statements

/--
Canonical conditional formal closure for every fixed positive even gap.

All semantic inputs are named in `PairConditionalClosureInputs`; the theorem
introduces no axiom and hides no unnamed bridge provider.
-/
theorem HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE
    (statements : PairStatements)
    (inputs : PairConditionalClosureInputs statements) :
    PairStatements.AllPrimePairs statements :=
  AX_RH_WX_PAIR_LOGDERIV_GRAM_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
    statements inputs.WX_PAIR_BRIDGE_SPINE
    { AX_RH := inputs.AX_RH
      WX_PAIR_LOGDERIV_GRAM := inputs.WX_PAIR_LOGDERIV_GRAM }

/-- Compatibility receiver when the bridge spine is supplied separately. -/
theorem HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE_OF_SPINE
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (inputs : PairAxiomInputs statements) :
    PairStatements.AllPrimePairs statements :=
  AX_RH_WX_PAIR_LOGDERIV_GRAM_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
    statements spine inputs

/--
Conditional formal closure with the pair-Gram work package exposed as five
named `WX_*` components. The bridge realization remains an explicit work input.
-/
theorem HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE_FROM_WX_COMPONENTS
    (statements : PairStatements)
    (hAX_RH : statements.riemannHypothesis)
    (hWX_PAIR_BRIDGE_SPINE : PairBridgeSpine statements)
    (components : PairLogDerivativeComponents statements) :
    PairStatements.AllPrimePairs statements :=
  HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_COMPONENTS
    statements hWX_PAIR_BRIDGE_SPINE components hAX_RH

/--
Every current work package, decomposed into individually named components.

The pair-Gram frontier contributes five `WX_*` components and the receiver
frontier contributes six `WX_*` bridge components.
-/
structure PairFullyDecomposedClosureInputs (statements : PairStatements) where
  AX_RH : statements.riemannHypothesis
  WX_PAIR_LOGDERIV_COMPONENTS : PairLogDerivativeComponents statements
  WX_PAIR_BRIDGE_COMPONENTS : PairBridgeWorkInputs statements

/--
Conditional formal closure with no opaque work bundle. All eleven unresolved
components are visible through `PairFullyDecomposedClosureInputs`.
-/
theorem HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE_FULLY_DECOMPOSED
    (statements : PairStatements)
    (inputs : PairFullyDecomposedClosureInputs statements) :
    PairStatements.AllPrimePairs statements :=
  HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_COMPONENTS statements
    (WX_PAIR_BRIDGE_SPINE_OF_COMPONENTS statements
      inputs.WX_PAIR_BRIDGE_COMPONENTS)
    inputs.WX_PAIR_LOGDERIV_COMPONENTS inputs.AX_RH

/--
Inputs after explicit user-authorized promotion of every current work package.

Constructing this bundle is the promotion event. No conversion from
`PairConditionalClosureInputs` is supplied, so neither work input can be
promoted by compilation, theorem application, or definitional reduction.
-/
structure PairPromotedAxiomInputs (statements : PairStatements) where
  AX_RH : statements.riemannHypothesis
  AX_PAIR_LOGDERIV_GRAM : statements.uniformLogDerivativeGram
  AX_PAIR_BRIDGE_SPINE : PairBridgeSpine statements

/--
A-Tier closure after RH, the pair-Gram package, and the bridge realization have
all explicitly received `AX_*` status.
-/
theorem AX_RH_AX_PAIR_LOGDERIV_GRAM_AX_PAIR_BRIDGE_SPINE_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
    (statements : PairStatements)
    (inputs : PairPromotedAxiomInputs statements) :
    PairStatements.AllPrimePairs statements :=
  HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_LOGDERIV statements
    inputs.AX_PAIR_BRIDGE_SPINE inputs.AX_RH inputs.AX_PAIR_LOGDERIV_GRAM

end AttackOnHardyLittlewood
