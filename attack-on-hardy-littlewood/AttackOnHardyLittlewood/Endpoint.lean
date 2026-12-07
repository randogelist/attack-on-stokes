import AttackOnHardyLittlewood.Core

/-!
# Soft A-Tier Hardy--Littlewood endpoints

The endpoint exposes exactly one family-specific unresolved input:
`AnalyticSpine.WX_AFFINE_TENSOR_H2`. All other reductions are supplied by the
registered spine and are composed here without adding axioms.
-/

namespace AttackOnHardyLittlewood

/--
Affine Hardy--Littlewood closure from the work-required centered tensor `H^2`
provider.
-/
theorem AHVR_HARDY_LITTLEWOOD_AFFINE
    (spine : AnalyticSpine)
    (family : AffineFamily)
    (hWX_AFFINE_TENSOR_H2 : spine.WX_AFFINE_TENSOR_H2 family) :
    spine.primePairHardyLittlewood family :=
  spine.primePairClosure family (spine.primePowerRemoval family)
    (spine.weightedClosure family
      (spine.localFactor family)
      (spine.mellinBridge family)
      (spine.tauberianClosure family)
      hWX_AFFINE_TENSOR_H2)

/--
Two-family density comparison once `WX_AFFINE_TENSOR_H2` is supplied for both
progression families.
-/
theorem AHVR_HARDY_LITTLEWOOD_TWO_FAMILY
    (spine : AnalyticSpine)
    (comparison : TwoFamilyComparison spine)
    (first second : AffineFamily)
    (hWX_FIRST : spine.WX_AFFINE_TENSOR_H2 first)
    (hWX_SECOND : spine.WX_AFFINE_TENSOR_H2 second) :
    comparison.densityRatio first second :=
  comparison.ratioClosure first second
    (AHVR_HARDY_LITTLEWOOD_AFFINE spine first hWX_FIRST)
    (AHVR_HARDY_LITTLEWOOD_AFFINE spine second hWX_SECOND)

end AttackOnHardyLittlewood
