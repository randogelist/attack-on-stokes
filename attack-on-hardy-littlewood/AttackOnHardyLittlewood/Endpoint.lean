import AttackOnHardyLittlewood.Core

/-!
# Soft A-Tier Hardy--Littlewood endpoints

The endpoint exposes exactly one family-specific analytic input:
`AnalyticSpine.affineTensorH2`.  All other reductions are supplied by the
registered spine and are composed here without adding axioms.
-/

namespace AttackOnHardyLittlewood

/--
Affine Hardy--Littlewood closure from the centered tensor `H^2` provider.

Mathematically, the conclusion is intended to encode

`#{p <= X : p and 2*k*p+1 prime} ~ S_k * X / log(X)^2`.
-/
theorem AHVR_HARDY_LITTLEWOOD_AFFINE
    (spine : AnalyticSpine)
    (family : AffineFamily)
    (hH2 : spine.affineTensorH2 family) :
    spine.primePairHardyLittlewood family :=
  spine.primePairClosure family (spine.primePowerRemoval family)
    (spine.weightedClosure family
      (spine.localFactor family)
      (spine.mellinBridge family)
      (spine.tauberianClosure family)
      hH2)

/--
Two-family density comparison once the affine tensor estimate is supplied for
both progression families.
-/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY
    (spine : AnalyticSpine)
    (comparison : TwoFamilyComparison spine)
    (first second : AffineFamily)
    (hFirst : spine.affineTensorH2 first)
    (hSecond : spine.affineTensorH2 second) :
    comparison.densityRatio first second :=
  comparison.ratioClosure first second
    (AHVR_HARDY_LITTLEWOOD_AFFINE spine first hFirst)
    (AHVR_HARDY_LITTLEWOOD_AFFINE spine second hSecond)

end AttackOnHardyLittlewood
