import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenBoundedLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CofinalHeightPrimeReceivers_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

attribute [local instance] Classical.propDecidable

/-- A selectable finite core inside the actual positive-face packet. -/
abbrev FaceAdaptiveCore (H : ℕ) :=
  Fin (positiveFaceWeightedPacket H).n → Prop

/-- Coordinatewise Fourier budget on the full finite face packet. -/
abbrev FaceAdaptiveBudget (H : ℕ) :=
  Fin (positiveFaceWeightedPacket H).n → ℕ

/-- A selected coordinate receives at least one Fourier level. -/
def FaceAdaptiveBudget.Admissible
    {H : ℕ} (S : FaceAdaptiveCore H) (B : FaceAdaptiveBudget H) : Prop :=
  ∀ i, S i → 1 ≤ B i

/-- Integer modes are supported on the selected core and respect its budget. -/
def FaceAdaptiveModeWithinBudget
    {H : ℕ} (S : FaceAdaptiveCore H) (B : FaceAdaptiveBudget H)
    (k : Fin (positiveFaceWeightedPacket H).n → ℤ) : Prop :=
  (∀ i, ¬ S i → k i = 0) ∧
  (∀ i, S i → Int.natAbs (k i) ≤ B i)

/-- Actual zero-ordinate linear form on the selected finite packet. -/
def faceAdaptiveLinearForm
    {H : ℕ}
    (k : Fin (positiveFaceWeightedPacket H).n → ℤ) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    (k i : ℝ) * (positiveFaceWeightedPacket H).frequency i

/-- Quarter-face compatibility for an exact selected relation. -/
def FaceAdaptiveQuarterCompatible
    {H : ℕ}
    (k : Fin (positiveFaceWeightedPacket H).n → ℤ) : Prop :=
  faceAdaptiveLinearForm k = 0 →
    ∃ q : ℤ,
      (∑ i : Fin (positiveFaceWeightedPacket H).n, k i) = 4 * q

/-- Face mass omitted by the selected core. -/
def faceAdaptiveTailMass
    {H : ℕ} (S : FaceAdaptiveCore H) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if S i then 0 else (positiveFaceWeightedPacket H).weight i

/-- Selected weighted Chen approximation error. -/
def faceAdaptiveApproximationCost
    {H : ℕ} (S : FaceAdaptiveCore H) (B : FaceAdaptiveBudget H) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if S i then
      faceChenFixedBudgetError (B i) *
        (positiveFaceWeightedPacket H).weight i
    else 0

/-- Selected dual-box entropy factor. -/
def faceAdaptiveEntropyFactor
    {H : ℕ} (S : FaceAdaptiveCore H) (B : FaceAdaptiveBudget H) : ℝ :=
  ∏ i : Fin (positiveFaceWeightedPacket H).n,
    if S i then (B i : ℝ) else 1

/-- Selected core mass. -/
def faceAdaptiveCoreMass
    {H : ℕ} (S : FaceAdaptiveCore H) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if S i then (positiveFaceWeightedPacket H).weight i else 0

/--
Coordinate-adapted weighted Chen theorem-port.

This is the literal finite-dimensional theorem shape suggested by Chen's
weighted l2 approximation: arbitrary selected coordinates, coordinatewise
Fourier budgets, compatible exact relations, and one nonzero-form gap.
-/
def QuantitativeChenFaceAdaptivePort : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ H : ℕ,
      ∀ S : FaceAdaptiveCore H,
        ∀ B : FaceAdaptiveBudget H, B.Admissible S →
          ∀ gap start L : ℝ,
            0 < gap →
            0 < L →
            (∀ k : Fin (positiveFaceWeightedPacket H).n → ℤ,
              FaceAdaptiveModeWithinBudget S B k →
              FaceAdaptiveQuarterCompatible k) →
            (∀ k : Fin (positiveFaceWeightedPacket H).n → ℤ,
              FaceAdaptiveModeWithinBudget S B k →
              faceAdaptiveLinearForm k ≠ 0 →
              gap ≤ |faceAdaptiveLinearForm k|) →
            ∃ t : ℝ,
              start ≤ t ∧ t ≤ start + L ∧
              (positiveFaceWeightedPacket H).positiveDefect t ≤
                2 * faceAdaptiveTailMass S +
                C * faceAdaptiveApproximationCost S B +
                C * faceAdaptiveCoreMass S *
                  faceAdaptiveEntropyFactor S B / (L * gap)

/--
Exact adaptive-core face research law.

For each requested final normalized defect and starting height, one may choose:
  * a larger critical-time slack;
  * one later height;
  * whichever finite subset of zero coordinates is worth controlling;
  * a coordinatewise finite Fourier budget;
  * one positive gap for the genuinely nonzero selected linear forms.

The four costs are paid explicitly:
  tail mass, finite approximation, entropy/gap localization, and exact-relation
  compatibility.  No fixed core cutoff, common budget, or prescribed gap
  profile is built into the research statement.
-/
def CanonicalFaceAdaptiveCoreCofinalEntropyGap : Prop :=
  ∀ slack₀ : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∀ H₀ : ℕ,
        ∃ slack : ℕ, slack₀ ≤ slack ∧
          ∃ H : ℕ, H₀ ≤ H ∧ positiveFaceActive H ∧
            ∃ S : FaceAdaptiveCore H,
              ∃ B : FaceAdaptiveBudget H, B.Admissible S ∧
                ∃ gap : ℝ, 0 < gap ∧
                  (∀ k : Fin (positiveFaceWeightedPacket H).n → ℤ,
                    FaceAdaptiveModeWithinBudget S B k →
                    FaceAdaptiveQuarterCompatible k) ∧
                  (∀ k : Fin (positiveFaceWeightedPacket H).n → ℤ,
                    FaceAdaptiveModeWithinBudget S B k →
                    faceAdaptiveLinearForm k ≠ 0 →
                    gap ≤ |faceAdaptiveLinearForm k|) ∧
                  2 * faceAdaptiveTailMass S ≤
                    (ε / 3) * (faceLogScale H) ^ 2 ∧
                  faceAdaptiveApproximationCost S B ≤
                    (ε / 3) * (faceLogScale H) ^ 2 ∧
                  faceAdaptiveCoreMass S *
                      faceAdaptiveEntropyFactor S B /
                      (faceBlockY slack H * gap) ≤
                    (ε / 3) * (faceLogScale H) ^ 2

/--
The adaptive law is the direct finite-dimensional arithmetic input to the
adaptive Chen theorem-port.
-/
def AdaptiveEntropyGapToCofinalHeightRecurrence : Prop :=
  QuantitativeChenFaceAdaptivePort →
  CanonicalFaceAdaptiveCoreCofinalEntropyGap →
    CofinalHeightPositiveFaceRecurrence

/--
The existing fixed thin-core/common-budget laws are stronger specializations.
A formal reduction can select the current faceCoreIndex and a constant budget;
this is finite reindexing plus the existing mass/Chen budget bounds.
-/
def ExistingFaceCoreImpliesAdaptive : Prop :=
  CriticalZeroCountSupport →
  FaceCoreAsymptotics →
  ChenFixedBudgetChoice →
  CanonicalFaceCoreCofinalEntropyGap →
    CanonicalFaceAdaptiveCoreCofinalEntropyGap

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
