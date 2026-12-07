/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

/-!
# Affine Hardy--Littlewood closure contract

Routine arithmetic, Mellin, Tauberian, and prime-power-removal steps are named
providers. The unresolved affine tensor `H^2` estimate is explicitly named
`WX_AFFINE_TENSOR_H2` under the AX/WX convention.
-/

namespace AttackOnHardyLittlewood

/-- The affine prime-pair family `n`, `2 * k * n + 1`, with `k >= 1`. -/
structure AffineFamily where
  multiplier : Nat
  multiplier_pos : 0 < multiplier

namespace AffineFamily

/-- The second affine form attached to a family. -/
def map (family : AffineFamily) (n : Nat) : Nat :=
  2 * family.multiplier * n + 1

@[simp] theorem map_zero (family : AffineFamily) : family.map 0 = 1 := by
  rfl

end AffineFamily

/--
The formal provider interface for the affine Hardy--Littlewood attack.

`WX_AFFINE_TENSOR_H2` is an unresolved work axiom. The other fields encode
routine or downstream propositions and theoremic bridges.
-/
structure AnalyticSpine where
  localFactorClosed : AffineFamily → Prop
  mellinBridgeClosed : AffineFamily → Prop
  tauberianClosureClosed : AffineFamily → Prop
  primePowerRemovalClosed : AffineFamily → Prop
  WX_AFFINE_TENSOR_H2 : AffineFamily → Prop
  weightedHardyLittlewood : AffineFamily → Prop
  primePairHardyLittlewood : AffineFamily → Prop
  localFactor : ∀ family, localFactorClosed family
  mellinBridge : ∀ family, mellinBridgeClosed family
  tauberianClosure : ∀ family, tauberianClosureClosed family
  primePowerRemoval : ∀ family, primePowerRemovalClosed family
  weightedClosure :
    ∀ family,
      localFactorClosed family →
      mellinBridgeClosed family →
      tauberianClosureClosed family →
      WX_AFFINE_TENSOR_H2 family →
      weightedHardyLittlewood family
  primePairClosure :
    ∀ family,
      primePowerRemovalClosed family →
      weightedHardyLittlewood family →
      primePairHardyLittlewood family

namespace AnalyticSpine

/-- Compatibility alias for the pre-convention field name. -/
abbrev affineTensorH2 (spine : AnalyticSpine) : AffineFamily → Prop :=
  spine.WX_AFFINE_TENSOR_H2

end AnalyticSpine

/-- The final comparison provider for two affine progression families. -/
structure TwoFamilyComparison (spine : AnalyticSpine) where
  densityRatio : AffineFamily → AffineFamily → Prop
  ratioClosure :
    ∀ first second,
      spine.primePairHardyLittlewood first →
      spine.primePairHardyLittlewood second →
      densityRatio first second

end AttackOnHardyLittlewood
