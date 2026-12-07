/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

/-!
# Affine Hardy--Littlewood closure contract

This module records the exact logical boundary of the current attack.  Routine
arithmetic, Mellin, Tauberian, and prime-power-removal steps are represented as
named providers.  The affine tensor `H^2` estimate remains the distinguished
analytic input.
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

The five `...Closed` predicates separate the paper-level obligations.  The
field `weightedClosure` assembles the singular-series, Mellin, Tauberian, and
affine tensor inputs into the weighted von Mangoldt asymptotic.  The field
`primePairClosure` removes proper prime powers and logarithmic weights.
-/
structure AnalyticSpine where
  localFactorClosed : AffineFamily → Prop
  mellinBridgeClosed : AffineFamily → Prop
  tauberianClosureClosed : AffineFamily → Prop
  primePowerRemovalClosed : AffineFamily → Prop
  affineTensorH2 : AffineFamily → Prop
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
      affineTensorH2 family →
      weightedHardyLittlewood family
  primePairClosure :
    ∀ family,
      primePowerRemovalClosed family →
      weightedHardyLittlewood family →
      primePairHardyLittlewood family

/-- The final comparison provider for two affine progression families. -/
structure TwoFamilyComparison (spine : AnalyticSpine) where
  densityRatio : AffineFamily → AffineFamily → Prop
  ratioClosure :
    ∀ first second,
      spine.primePairHardyLittlewood first →
      spine.primePairHardyLittlewood second →
      densityRatio first second

end AttackOnHardyLittlewood
