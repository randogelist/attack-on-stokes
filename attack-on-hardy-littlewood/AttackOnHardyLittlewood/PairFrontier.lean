import AttackOnHardyLittlewood.PairEndpoint

/-!
# Analytic frontier decomposition for Hardy--Littlewood pairs

The pair logarithmic-derivative Gram package is intentionally decomposed into
five named inputs.  The Riemann-hypothesis or crossed-zero control remains a
separate premise of the receiving theorem; it is not hidden in this structure.
-/

namespace AttackOnHardyLittlewood

/--
Components needed to assemble the moving logarithmic-derivative pair package.

The intended mathematical roles are:

* `shiftBoxUniformity`: uniformity in the moving complex-shift box;
* `diagonalIdentification`: the exact diagonal Dirichlet-series main term;
* `singularSeriesIdentification`: the off-diagonal Euler/Ramanujan main term;
* `movingMellinControl`: domination and limit interchange for the selector
  and Mellin family;
* `subcriticalError`: an error small enough after Mellin inversion.

The structure contains proofs that each named component is available and one
assembly map into `PairStatements.uniformLogDerivativeGram`.  It does not
assert any of those propositions by itself.
-/
structure PairLogDerivativeComponents (statements : PairStatements) where
  shiftBoxUniformity : Prop
  diagonalIdentification : Prop
  singularSeriesIdentification : Prop
  movingMellinControl : Prop
  subcriticalError : Prop
  shiftBoxUniformityClosed : shiftBoxUniformity
  diagonalIdentificationClosed : diagonalIdentification
  singularSeriesIdentificationClosed : singularSeriesIdentification
  movingMellinControlClosed : movingMellinControl
  subcriticalErrorClosed : subcriticalError
  assemble :
    shiftBoxUniformity →
    diagonalIdentification →
    singularSeriesIdentification →
    movingMellinControl →
    subcriticalError →
    statements.uniformLogDerivativeGram

/-- Assemble the selected pair-Gram package from its five explicit parts. -/
theorem PAIR_LOGDERIV_GRAM_PACKAGE_OF_COMPONENTS
    (statements : PairStatements)
    (components : PairLogDerivativeComponents statements) :
    statements.uniformLogDerivativeGram :=
  components.assemble
    components.shiftBoxUniformityClosed
    components.diagonalIdentificationClosed
    components.singularSeriesIdentificationClosed
    components.movingMellinControlClosed
    components.subcriticalErrorClosed

/--
All fixed even-gap prime-pair asymptotics from RH and the decomposed Gram
frontier.  This theorem only composes already supplied components.
-/
theorem HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_COMPONENTS
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (components : PairLogDerivativeComponents statements)
    (hRH : statements.riemannHypothesis) :
    PairStatements.AllPrimePairs statements :=
  HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_LOGDERIV statements spine hRH
    (PAIR_LOGDERIV_GRAM_PACKAGE_OF_COMPONENTS statements components)

/--
AHVRPNT-facing component assembly.  The AHVRPNT interface still receives a
separate two-point input; the component package only makes the internal Gram
obligations auditable.
-/
theorem AHVRPNT_HARDY_LITTLEWOOD_PAIR_FROM_COMPONENTS
    (statements : PairStatements)
    (spine : PairBridgeSpine statements)
    (interface : AHVRPairInterface statements)
    (components : PairLogDerivativeComponents statements)
    (hAHVRPNT : interface.ahvrpnt)
    (hTwoPoint : interface.twoPointInput)
    (hCompatibility :
      interface.gramClosure hAHVRPNT hTwoPoint =
        PAIR_LOGDERIV_GRAM_PACKAGE_OF_COMPONENTS statements components) :
    PairStatements.AllPrimePairs statements := by
  have hGram : statements.uniformLogDerivativeGram :=
    PAIR_LOGDERIV_GRAM_PACKAGE_OF_COMPONENTS statements components
  exact HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_LOGDERIV statements spine
    (interface.rhClosure hAHVRPNT) hGram

end AttackOnHardyLittlewood
