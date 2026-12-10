import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreSparseCostSplit_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreAsymptoticsPort_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CofinalHeightPrimeReceivers_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Weighted quadratic approximation cost from Gonek--Montgomery Theorem 5.1,
after conversion from distance-mod-one squared to the WA07 radian face defect.

Coordinates with budget zero are omitted and handled separately.
-/
noncomputable def faceGMSparseQuadraticCost
    {H : ℕ} (B : FaceCoreSparseBudget H) : ℝ :=
  (Real.pi ^ 4 / 8) *
    ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
      if B s = 0 then 0
      else faceCoreWeightAtZero H s / (B s : ℝ) ^ 2

/--
Dimension-free localized Gonek--Montgomery face cost.

The localization term contains retained mass but NO Cartesian entropy factor.
-/
noncomputable def faceGMSparseTotalCost
    {H : ℕ} (slack : ℕ) (B : FaceCoreSparseBudget H) (gap : ℝ) : ℝ :=
  2 * faceSparseOmittedMass B +
    faceGMSparseQuadraticCost B +
    2 * Real.pi ^ 3 * faceSparseRetainedMass B /
      (faceBlockY slack H * gap)

/-- Quadratic approximation cost is nonnegative. -/
theorem faceGMSparseQuadraticCost_nonneg
    {H : ℕ} (B : FaceCoreSparseBudget H) :
    0 ≤ faceGMSparseQuadraticCost B := by
  unfold faceGMSparseQuadraticCost
  positivity

/-- Total GM sparse cost is nonnegative for a positive gap. -/
theorem faceGMSparseTotalCost_nonneg
    {H slack : ℕ} {B : FaceCoreSparseBudget H} {gap : ℝ}
    (hgap : 0 < gap) :
    0 ≤ faceGMSparseTotalCost slack B gap := by
  unfold faceGMSparseTotalCost
  have homit := faceSparseOmittedMass_nonneg B
  have hquad := faceGMSparseQuadraticCost_nonneg B
  have hret : 0 ≤ faceSparseRetainedMass B := by
    unfold faceSparseRetainedMass
    apply Finset.sum_nonneg
    intro s _
    by_cases hs : B s = 0
    · simp [hs]
    · simp [hs, faceCoreWeightAtZero,
        (positiveFaceWeightedPacket H).weight_nonneg]
  positivity

/--
Published localized weighted Kronecker theorem in the sparse retained-coordinate
specialization.

The gap assumption implies bounded M-independence of the retained ordinates.
No target-compatibility condition is needed because exact bounded relations are
excluded by gap>0.

The numerical constants come from Gonek--Montgomery Theorem 5.1 after
lambda=gamma/(2*pi) and the elementary WA07 phase-defect inequality.
-/
def QuantitativeGMFaceCoreSparseIndependentPort : Prop :=
  ∀ H : ℕ,
    ∀ B : FaceCoreSparseBudget H,
      ∀ gap start L : ℝ,
        0 < gap →
        0 < L →
        2 * Real.pi ≤ L * gap →
        (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
          FaceCoreModeWithinSparseBudget B k →
          (∃ s, k s ≠ 0) →
          gap ≤ |faceCoreLinearForm H k|) →
        ∃ t : ℝ,
          start ≤ t ∧ t ≤ start + L ∧
          faceCorePositiveDefect H t ≤
            2 * faceSparseOmittedMass B +
            faceGMSparseQuadraticCost B +
            2 * Real.pi ^ 3 * faceSparseRetainedMass B / (L * gap)

/--
Dimension-free sparse face research law.

Unlike the compatible-dependency Chen law, this route requires bounded
independence of the RETAINED coordinates, but pays no exponential entropy.
-/
def CanonicalFaceCoreSparseIndependentGMScalarLaw : Prop :=
  ∀ slack₀ : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∃ slack : ℕ, slack₀ ≤ slack ∧
        ∀ H₀ : ℕ,
          ∃ H : ℕ, H₀ ≤ H ∧ positiveFaceActive H ∧
            ∃ B : FaceCoreSparseBudget H,
              ∃ gap : ℝ, 0 < gap ∧
                2 * Real.pi ≤ faceBlockY slack H * gap ∧
                (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
                  FaceCoreModeWithinSparseBudget B k →
                  (∃ s, k s ≠ 0) →
                  gap ≤ |faceCoreLinearForm H k|) ∧
                faceGMSparseTotalCost slack B gap ≤
                  ε * (faceLogScale H) ^ 2

/--
The dimension-free GM sparse law supplies the same cofinal-height phase
recurrence as the entropy-heavy compatible Chen route.
-/
theorem sparseIndependentGM_to_cofinalHeightRecurrence
    (hAsym : FaceCoreAsymptotics)
    (hPort : QuantitativeGMFaceCoreSparseIndependentPort)
    (hLaw : CanonicalFaceCoreSparseIndependentGMScalarLaw) :
    CofinalHeightPositiveFaceRecurrence := by
  intro slack₀ ε hε
  obtain ⟨slack, hslack, hLawH⟩ :=
    hLaw slack₀ (ε / 2) (by linarith)
  obtain ⟨Ntail, hTail⟩ := hAsym.1 (ε / 4) (by linarith)
  refine ⟨slack, hslack, ?_⟩
  intro H₀
  obtain ⟨H, hH, hActive, B, gap, hgap, hLg,
    hForms, hCost⟩ :=
    hLawH (max H₀ Ntail)
  have hH₀' : H₀ ≤ H := (le_max_left H₀ Ntail).trans hH
  have ht : Ntail ≤ H := (le_max_right H₀ Ntail).trans hH
  let start : ℝ := faceBlockY slack H - (1 / 2 : ℝ)
  let L : ℝ := faceBlockY slack H
  have hL : 0 < L := by
    dsimp [L, faceBlockY]
    positivity
  obtain ⟨t, hstart, hend, hcore⟩ :=
    hPort H B gap start L hgap hL (by simpa [L] using hLg) hForms
  have hleft : (positiveFaceRequest slack H).left < t := by
    change faceBlockY slack H - 1 < t
    dsimp [start] at hstart
    linarith
  have hright : t < (positiveFaceRequest slack H).right := by
    change t < 2 * faceBlockY slack H + 1
    dsimp [start, L] at hend
    linarith
  have hcoreBound :
      faceCorePositiveDefect H t ≤
        (ε / 2) * (faceLogScale H) ^ 2 := by
    exact hcore.trans (by
      simpa [faceGMSparseTotalCost, L] using hCost)
  have htailMass :
      (positiveFaceWeightedPacket H).mass - faceCoreMass H ≤
        (ε / 4) * (faceLogScale H) ^ 2 :=
    hTail H ht
  have htailDef :
      faceTailPositiveDefect H t ≤
        (ε / 2) * (faceLogScale H) ^ 2 := by
    exact (faceTailPositiveDefect_le H t).trans
      (by
        have hx := mul_le_mul_of_nonneg_left htailMass
          (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith)
  refine ⟨H, hH₀', hActive, t, ⟨hleft, hright⟩, ?_⟩
  rw [positiveDefect_eq_core_add_tail]
  linarith

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
