import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreCofinalEntropyGap_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreClassicalBridge_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Weight of one distinct core zero in the canonical positive-face packet. -/
noncomputable def faceCoreWeightAtZero
    (H : ℕ) (s : ZetaCriticalZeroUpToHeight (faceCoreHeight H)) : ℝ :=
  (positiveFaceWeightedPacket H).weight
    ((faceCoreIndexEquivZero H).symm s).1

/-- Coordinatewise positive Fourier truncation budget. -/
abbrev FaceCoreBudget (H : ℕ) :=
  ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℕ

/-- Every retained coordinate receives at least one Fourier level. -/
def FaceCoreBudget.Admissible {H : ℕ} (B : FaceCoreBudget H) : Prop :=
  ∀ s, 1 ≤ B s

/-- Integer mode lies inside a coordinatewise budget box. -/
def FaceCoreModeWithinWeightedBudget
    {H : ℕ} (B : FaceCoreBudget H)
    (k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ) : Prop :=
  ∀ s, Int.natAbs (k s) ≤ B s

/--
Exact weighted finite-Fourier approximation cost in the normalization already
used by the common-budget Chen receiver.
-/
noncomputable def faceWeightedBudgetApproximationCost
    {H : ℕ} (B : FaceCoreBudget H) : ℝ :=
  ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
    faceChenFixedBudgetError (B s) * faceCoreWeightAtZero H s

/-- Exact dual-box entropy factor: common budget B_s=M gives M^N. -/
noncomputable def faceWeightedBudgetEntropyFactor
    {H : ℕ} (B : FaceCoreBudget H) : ℝ :=
  ∏ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
    (B s : ℝ)

/--
Variable-budget quantitative Chen theorem-port.

This is the natural weighted version of the already prepared common-M port:
the approximation cost is coordinatewise and the localization entropy is the
product of the coordinate budgets.
-/
def QuantitativeChenFaceCoreWeightedBudgetPort : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ H : ℕ,
      ∀ B : FaceCoreBudget H, B.Admissible →
        ∀ gap start L : ℝ,
          0 < gap →
          0 < L →
          (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
            FaceCoreModeWithinWeightedBudget B k →
            FaceCoreQuarterCompatible k) →
          (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
            FaceCoreModeWithinWeightedBudget B k →
            faceCoreLinearForm H k ≠ 0 →
            gap ≤ |faceCoreLinearForm H k|) →
          ∃ t : ℝ,
            start ≤ t ∧ t ≤ start + L ∧
            faceCorePositiveDefect H t ≤
              C₁ * faceWeightedBudgetApproximationCost B +
              C₂ * faceCoreMass H *
                faceWeightedBudgetEntropyFactor B / (L * gap)

/--
Exact weighted-budget face research threshold.

For every lower slack threshold and requested normalized defect, arbitrarily
far out one may select:
  * a larger critical-time slack;
  * one coordinatewise finite Fourier budget;
  * a positive nonzero-form gap;
such that:
  * exact budgeted relations are quarter-compatible;
  * approximation cost is small relative to (log T)^2;
  * entropy/gap localization cost is small.

No common budget M and no prescribed gap profile are required.
-/
def CanonicalFaceCoreWeightedBudgetCofinalEntropyGap : Prop :=
  ∀ slack₀ : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∀ H₀ : ℕ,
        ∃ slack : ℕ, slack₀ ≤ slack ∧
          ∃ H : ℕ, H₀ ≤ H ∧ positiveFaceActive H ∧
            ∃ B : FaceCoreBudget H, B.Admissible ∧
              ∃ gap : ℝ, 0 < gap ∧
                (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
                  FaceCoreModeWithinWeightedBudget B k →
                  FaceCoreQuarterCompatible k) ∧
                (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
                  FaceCoreModeWithinWeightedBudget B k →
                  faceCoreLinearForm H k ≠ 0 →
                  gap ≤ |faceCoreLinearForm H k|) ∧
                faceWeightedBudgetApproximationCost B ≤
                  ε * (faceLogScale H) ^ 2 ∧
                faceCoreMass H *
                    faceWeightedBudgetEntropyFactor B /
                    (faceBlockY slack H * gap) ≤
                  ε * (faceLogScale H) ^ 2

/--
Receiver-compatible weighted-budget law.

Choose the larger critical-time slack once, then weighted budget/gap data exist
at arbitrarily large heights for every requested normalized cost.
-/
def CanonicalFaceCoreWeightedBudgetSlackCofinalEntropyGap : Prop :=
  ∀ slack₀ : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∃ slack : ℕ, slack₀ ≤ slack ∧
        ∀ H₀ : ℕ,
          ∃ H : ℕ, H₀ ≤ H ∧ positiveFaceActive H ∧
            ∃ B : FaceCoreBudget H, B.Admissible ∧
              ∃ gap : ℝ, 0 < gap ∧
                (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
                  FaceCoreModeWithinWeightedBudget B k →
                  FaceCoreQuarterCompatible k) ∧
                (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
                  FaceCoreModeWithinWeightedBudget B k →
                  faceCoreLinearForm H k ≠ 0 →
                  gap ≤ |faceCoreLinearForm H k|) ∧
                faceWeightedBudgetApproximationCost B ≤
                  ε * (faceLogScale H) ^ 2 ∧
                faceCoreMass H *
                    faceWeightedBudgetEntropyFactor B /
                    (faceBlockY slack H * gap) ≤
                  ε * (faceLogScale H) ^ 2

/--
Common-budget cofinal entropy-gap is a stronger special case of the weighted
law after choosing B_s=M. The existing ChenFixedBudgetChoice supplies the
approximation-cost choice theoremically.
-/
def CommonBudgetEntropyGapToWeighted : Prop :=
  CriticalZeroCountSupport →
  FaceCoreAsymptotics →
  ChenFixedBudgetChoice →
  CanonicalFaceCoreCofinalEntropyGap →
    CanonicalFaceCoreWeightedBudgetCofinalEntropyGap

/--
The weighted law is the direct arithmetic input to the weighted Chen port.
-/
def WeightedEntropyGapToCofinalHeightRecurrence : Prop :=
  CriticalZeroCountSupport →
  FaceCoreAsymptotics →
  QuantitativeChenFaceCoreWeightedBudgetPort →
  CanonicalFaceCoreWeightedBudgetCofinalEntropyGap →
    CofinalHeightPositiveFaceRecurrence

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
