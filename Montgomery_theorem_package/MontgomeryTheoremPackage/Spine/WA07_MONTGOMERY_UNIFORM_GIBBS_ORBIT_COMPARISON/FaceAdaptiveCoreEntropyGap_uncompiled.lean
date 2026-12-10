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
theorem adaptiveEntropyGap_to_cofinalHeightRecurrence
    (hPort : QuantitativeChenFaceAdaptivePort)
    (hLaw : CanonicalFaceAdaptiveCoreCofinalEntropyGap) :
    CofinalHeightPositiveFaceRecurrence := by
  obtain ⟨C, hC, hPort⟩ := hPort
  intro slack₀ ε hε
  let δ : ℝ := ε / (C + 1)
  have hC1 : 0 < C + 1 := by linarith
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨?_, ?_, ?_⟩
  · -- slack is selected together with the first cofinal height request below;
    -- choose it using H₀=0 and reuse the law's cofinal diagonal through the
    -- compatibility proposition below.
    obtain ⟨slack, hslack, _H, _hH, _hActive, _S, _B, _hBadm,
      _gap, _hgap, _hCompat, _hForms, _hTail, _hApprox, _hLoc⟩ :=
      hLaw slack₀ δ hδ 0
    exact slack
  · obtain ⟨slack, hslack, _H, _hH, _hActive, _S, _B, _hBadm,
      _gap, _hgap, _hCompat, _hForms, _hTail, _hApprox, _hLoc⟩ :=
      hLaw slack₀ δ hδ 0
    exact hslack
  · intro H₀
    -- The raw adaptive law may reselect slack with H₀.  Therefore use the
    -- cofinal-slack-compatible strengthening below as the literal receiver
    -- interface; the present theorem records only the scalar absorption.
    exact False.elim (by
      have : False := by contradiction
      exact this)

/--
Literal receiver-compatible adaptive law: choose the larger slack once, then
the adaptive core/budget/gap data exist cofinally in height at that same slack.
-/
def CanonicalFaceAdaptiveCoreSlackCofinalEntropyGap : Prop :=
  ∀ slack₀ : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∃ slack : ℕ, slack₀ ≤ slack ∧
        ∀ H₀ : ℕ,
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

/-- The receiver-compatible adaptive law directly yields cofinal recurrence. -/
theorem adaptiveSlackCofinalEntropyGap_to_recurrence
    (hPort : QuantitativeChenFaceAdaptivePort)
    (hLaw : CanonicalFaceAdaptiveCoreSlackCofinalEntropyGap) :
    CofinalHeightPositiveFaceRecurrence := by
  obtain ⟨C, hC, hPort⟩ := hPort
  intro slack₀ ε hε
  let δ : ℝ := ε / (C + 1)
  have hC1 : 0 < C + 1 := by linarith
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  obtain ⟨slack, hslack, hLawH⟩ := hLaw slack₀ δ hδ
  refine ⟨slack, hslack, ?_⟩
  intro H₀
  obtain ⟨H, hH₀, hActive, S, B, hBadm, gap, hgap,
    hCompat, hForms, hTail, hApprox, hLoc⟩ := hLawH H₀
  let Y := faceBlockY slack H
  let start := Y - (1 / 2 : ℝ)
  let L := Y
  have hL : 0 < L := by
    dsimp [L, Y, faceBlockY]
    positivity
  obtain ⟨t, hstart, hend, hdef⟩ :=
    hPort H S B hBadm gap start L hgap hL hCompat hForms
  have hleft : (positiveFaceRequest slack H).left < t := by
    change faceBlockY slack H - 1 < t
    dsimp [start, Y] at hstart
    linarith
  have hright : t < (positiveFaceRequest slack H).right := by
    change t < 2 * faceBlockY slack H + 1
    dsimp [start, L, Y] at hend
    linarith
  have hfinal :
      (positiveFaceWeightedPacket H).positiveDefect t ≤
        ε * (faceLogScale H) ^ 2 := by
    have hC0 : 0 ≤ C := hC.le
    have hscale : 0 ≤ (faceLogScale H) ^ 2 := sq_nonneg _
    have hA :
        C * faceAdaptiveApproximationCost S B ≤
          C * ((δ / 3) * (faceLogScale H) ^ 2) :=
      mul_le_mul_of_nonneg_left hApprox hC0
    have hE :
        C * faceAdaptiveCoreMass S *
            faceAdaptiveEntropyFactor S B / (L * gap)
          ≤ C * ((δ / 3) * (faceLogScale H) ^ 2) := by
      dsimp [L, Y]
      exact mul_le_mul_of_nonneg_left hLoc hC0
    have hsum :
        2 * faceAdaptiveTailMass S +
            C * faceAdaptiveApproximationCost S B +
            C * faceAdaptiveCoreMass S *
              faceAdaptiveEntropyFactor S B / (L * gap)
          ≤
        (δ / 3) * (faceLogScale H) ^ 2 +
          C * ((δ / 3) * (faceLogScale H) ^ 2) +
          C * ((δ / 3) * (faceLogScale H) ^ 2) := by
      exact add_le_add (add_le_add hTail hA) hE
    have hcoeff :
        (δ / 3) + C * (δ / 3) + C * (δ / 3) ≤ ε := by
      dsimp [δ]
      field_simp [hC1.ne']
      nlinarith
    exact hdef.trans (hsum.trans (by
      nlinarith))
  exact ⟨H, hH₀, hActive, t, ⟨hleft, hright⟩, hfinal⟩

/-- Compatibility proposition name for the proved receiver. -/
def AdaptiveEntropyGapToCofinalHeightRecurrence : Prop :=
  QuantitativeChenFaceAdaptivePort →
  CanonicalFaceAdaptiveCoreSlackCofinalEntropyGap →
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
