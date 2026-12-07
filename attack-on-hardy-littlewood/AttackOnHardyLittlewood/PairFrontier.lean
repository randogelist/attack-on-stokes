import AttackOnHardyLittlewood.PairEndpoint

/-!
# Analytic frontier decomposition for Hardy--Littlewood pairs

Every unresolved component is named `WX_*`. The accepted RH input remains
separate and is named `AX_RH` by `PairAxiomInputs`.
-/

namespace AttackOnHardyLittlewood

/--
Components needed to assemble the moving logarithmic-derivative pair package.
Each proposition is an unresolved work axiom and therefore carries the `WX_`
prefix. The accompanying `hWX_*` fields are supplied witnesses, not promotions
to accepted A-Tier axioms.
-/
structure PairLogDerivativeComponents (statements : PairStatements) where
  WX_SHIFT_BOX_UNIFORMITY : Prop
  WX_DIAGONAL_IDENTIFICATION : Prop
  WX_SINGULAR_SERIES_IDENTIFICATION : Prop
  WX_MOVING_MELLIN_CONTROL : Prop
  WX_SUBCRITICAL_ERROR : Prop
  hWX_SHIFT_BOX_UNIFORMITY : WX_SHIFT_BOX_UNIFORMITY
  hWX_DIAGONAL_IDENTIFICATION : WX_DIAGONAL_IDENTIFICATION
  hWX_SINGULAR_SERIES_IDENTIFICATION : WX_SINGULAR_SERIES_IDENTIFICATION
  hWX_MOVING_MELLIN_CONTROL : WX_MOVING_MELLIN_CONTROL
  hWX_SUBCRITICAL_ERROR : WX_SUBCRITICAL_ERROR
  assemble :
    WX_SHIFT_BOX_UNIFORMITY →
    WX_DIAGONAL_IDENTIFICATION →
    WX_SINGULAR_SERIES_IDENTIFICATION →
    WX_MOVING_MELLIN_CONTROL →
    WX_SUBCRITICAL_ERROR →
    statements.uniformLogDerivativeGram

/-- Assemble the unresolved pair-Gram work axiom from its five WX components. -/
theorem WX_PAIR_LOGDERIV_GRAM_OF_COMPONENTS
    (statements : PairStatements)
    (components : PairLogDerivativeComponents statements) :
    statements.uniformLogDerivativeGram :=
  components.assemble
    components.hWX_SHIFT_BOX_UNIFORMITY
    components.hWX_DIAGONAL_IDENTIFICATION
    components.hWX_SINGULAR_SERIES_IDENTIFICATION
    components.hWX_MOVING_MELLIN_CONTROL
    components.hWX_SUBCRITICAL_ERROR

/-- Backward-compatible receiver name for the WX component assembly. -/
theorem PAIR_LOGDERIV_GRAM_PACKAGE_OF_COMPONENTS
    (statements : PairStatements)
    (components : PairLogDerivativeComponents statements) :
    statements.uniformLogDerivativeGram :=
  WX_PAIR_LOGDERIV_GRAM_OF_COMPONENTS statements components

/--
All fixed even-gap prime-pair asymptotics from `AX_RH` and the decomposed
`WX_PAIR_LOGDERIV_GRAM` frontier.
-/
theorem HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_COMPONENTS
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (components : PairLogDerivativeComponents statements)
    (hAX_RH : statements.riemannHypothesis) :
    PairStatements.AllPrimePairs statements :=
  HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_LOGDERIV statements spine hAX_RH
    (WX_PAIR_LOGDERIV_GRAM_OF_COMPONENTS statements components)

/--
AHVRPNT-facing interface whose second-order closure returns the decomposed WX
component package rather than a preassembled opaque proposition.
-/
structure AHVRPairComponentInterface (statements : PairStatements) where
  AX_AHVRPNT : Prop
  WX_TWO_POINT_INPUT : Prop
  rhClosure : AX_AHVRPNT → statements.riemannHypothesis
  componentsClosure :
    AX_AHVRPNT →
    WX_TWO_POINT_INPUT →
    PairLogDerivativeComponents statements

namespace AHVRPairComponentInterface

/-- Forget the internal WX decomposition and recover the original interface. -/
def toPairInterface
    {statements : PairStatements}
    (interface : AHVRPairComponentInterface statements) :
    AHVRPairInterface statements where
  AX_AHVRPNT := interface.AX_AHVRPNT
  WX_TWO_POINT_INPUT := interface.WX_TWO_POINT_INPUT
  rhClosure := interface.rhClosure
  gramClosure := by
    intro hAX_AHVRPNT hWX_TWO_POINT_INPUT
    exact WX_PAIR_LOGDERIV_GRAM_OF_COMPONENTS statements
      (interface.componentsClosure hAX_AHVRPNT hWX_TWO_POINT_INPUT)

end AHVRPairComponentInterface

/--
`AX_AHVRPNT` plus `WX_TWO_POINT_INPUT` closes the fixed-gap spine through the
five-component WX frontier. No work component is inferred from AHVRPNT alone.
-/
theorem AHVRPNT_HARDY_LITTLEWOOD_PAIR_FROM_COMPONENTS
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (interface : AHVRPairComponentInterface statements)
    (hAX_AHVRPNT : interface.AX_AHVRPNT)
    (hWX_TWO_POINT_INPUT : interface.WX_TWO_POINT_INPUT) :
    PairStatements.AllPrimePairs statements :=
  AHVRPNT_HARDY_LITTLEWOOD_PAIR_ALL_FIXED statements spine
    (AHVRPairComponentInterface.toPairInterface interface)
    hAX_AHVRPNT hWX_TWO_POINT_INPUT

/-- Canonical AX/WX name for the decomposed AHVRPNT closure. -/
theorem AX_AHVRPNT_WX_COMPONENTS_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (interface : AHVRPairComponentInterface statements)
    (hAX_AHVRPNT : interface.AX_AHVRPNT)
    (hWX_TWO_POINT_INPUT : interface.WX_TWO_POINT_INPUT) :
    PairStatements.AllPrimePairs statements :=
  AHVRPNT_HARDY_LITTLEWOOD_PAIR_FROM_COMPONENTS statements spine interface
    hAX_AHVRPNT hWX_TWO_POINT_INPUT

end AttackOnHardyLittlewood
