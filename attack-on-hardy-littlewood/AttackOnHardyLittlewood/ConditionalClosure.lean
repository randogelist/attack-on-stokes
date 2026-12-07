import AttackOnHardyLittlewood.PairFrontier

/-!
# Fixed-gap Hardy--Littlewood conditional formal closure

This module gives the AX/WX conditional result a stable public front door.
`AX_RH` is accepted at A-Tier. `WX_PAIR_LOGDERIV_GRAM` and its decomposed
components remain work obligations. Nothing in this module promotes a `WX_*`
input to `AX_*`.
-/

namespace AttackOnHardyLittlewood

/--
Canonical conditional formal closure for every fixed positive even gap.

The theorem introduces no axiom. It consumes the accepted `AX_RH` witness and
the unresolved `WX_PAIR_LOGDERIV_GRAM` witness from `PairAxiomInputs`.
-/
theorem HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (inputs : PairAxiomInputs statements) :
    PairStatements.AllPrimePairs statements :=
  AX_RH_WX_PAIR_LOGDERIV_GRAM_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
    statements spine inputs

/--
Conditional formal closure with the work package exposed as five named
`WX_*` components.
-/
theorem HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE_FROM_WX_COMPONENTS
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (hAX_RH : statements.riemannHypothesis)
    (components : PairLogDerivativeComponents statements) :
    PairStatements.AllPrimePairs statements :=
  HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_COMPONENTS
    statements spine components hAX_RH

/--
Inputs after an explicit user-authorized promotion of the pair-Gram work axiom.

Constructing this bundle is the promotion event. No conversion from
`PairAxiomInputs` is supplied, so `WX_PAIR_LOGDERIV_GRAM` cannot be promoted by
compilation, theorem application, or definitional reduction.
-/
structure PairPromotedAxiomInputs (statements : PairStatements) where
  AX_RH : statements.riemannHypothesis
  AX_PAIR_LOGDERIV_GRAM : statements.uniformLogDerivativeGram

/--
A-Tier closure after both RH and the pair-Gram package have explicitly accepted
`AX_*` status.
-/
theorem AX_RH_AX_PAIR_LOGDERIV_GRAM_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (inputs : PairPromotedAxiomInputs statements) :
    PairStatements.AllPrimePairs statements :=
  HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_LOGDERIV statements spine
    inputs.AX_RH inputs.AX_PAIR_LOGDERIV_GRAM

end AttackOnHardyLittlewood
