import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreWeightedBudgetReceiver_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Total weighted Chen cost at one selected face height.

It is exactly the sum of:
  * coordinatewise finite-Fourier approximation cost;
  * weighted localization/entropy cost.
-/
noncomputable def faceWeightedChenTotalCost
    {H : ℕ} (slack : ℕ) (B : FaceCoreBudget H) (gap : ℝ) : ℝ :=
  faceWeightedBudgetApproximationCost B +
    faceCoreMass H * faceWeightedBudgetEntropyFactor B /
      (faceBlockY slack H * gap)

/-- The weighted approximation cost is nonnegative. -/
theorem faceWeightedBudgetApproximationCost_nonneg
    {H : ℕ} (B : FaceCoreBudget H) :
    0 ≤ faceWeightedBudgetApproximationCost B := by
  unfold faceWeightedBudgetApproximationCost
  apply Finset.sum_nonneg
  intro s _
  unfold faceChenFixedBudgetError faceCoreWeightAtZero
  positivity

/-- The weighted entropy factor is nonnegative. -/
theorem faceWeightedBudgetEntropyFactor_nonneg
    {H : ℕ} (B : FaceCoreBudget H) :
    0 ≤ faceWeightedBudgetEntropyFactor B := by
  unfold faceWeightedBudgetEntropyFactor
  positivity

/-- The total weighted cost is nonnegative for a positive gap. -/
theorem faceWeightedChenTotalCost_nonneg
    {H slack : ℕ} {B : FaceCoreBudget H} {gap : ℝ}
    (hgap : 0 < gap) :
    0 ≤ faceWeightedChenTotalCost slack B gap := by
  unfold faceWeightedChenTotalCost
  have hm : 0 ≤ faceCoreMass H := by
    unfold faceCoreMass
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : faceCoreIndex H i
    · simp [hi, (positiveFaceWeightedPacket H).weight_nonneg i]
    · simp [hi]
  have he := faceWeightedBudgetEntropyFactor_nonneg B
  have hden : 0 < faceBlockY slack H * gap := by positivity
  exact add_nonneg
    (faceWeightedBudgetApproximationCost_nonneg B)
    (div_nonneg (mul_nonneg hm he) hden.le)

/--
Scalar weighted-budget face law.

Choose one larger slack for each requested precision.  Cofinally in height,
choose a coordinatewise budget and compatible nonzero-form gap whose TOTAL
Chen cost is o((log T)^2).

This is the weighted analogue of the earlier scalar Chen-gain normal form.
-/
def CanonicalFaceCoreWeightedScalarCostLaw : Prop :=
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
                faceWeightedChenTotalCost slack B gap ≤
                  ε * (faceLogScale H) ^ 2

/-- Two separate weighted budgets imply the scalar total-cost law. -/
theorem weightedSlackEntropyGap_to_scalarCost
    (h : CanonicalFaceCoreWeightedBudgetSlackCofinalEntropyGap) :
    CanonicalFaceCoreWeightedScalarCostLaw := by
  intro slack₀ ε hε
  obtain ⟨slack, hslack, hLaw⟩ :=
    h slack₀ (ε / 2) (by linarith)
  refine ⟨slack, hslack, ?_⟩
  intro H₀
  obtain ⟨H, hH, hActive, B, hBadm, gap, hgap,
    hCompat, hForms, hApprox, hLoc⟩ := hLaw H₀
  refine ⟨H, hH, hActive, B, hBadm, gap, hgap,
    hCompat, hForms, ?_⟩
  unfold faceWeightedChenTotalCost
  linarith

/-- Scalar total-cost law implies each separate weighted budget. -/
theorem scalarCost_to_weightedSlackEntropyGap
    (h : CanonicalFaceCoreWeightedScalarCostLaw) :
    CanonicalFaceCoreWeightedBudgetSlackCofinalEntropyGap := by
  intro slack₀ ε hε
  obtain ⟨slack, hslack, hLaw⟩ := h slack₀ ε hε
  refine ⟨slack, hslack, ?_⟩
  intro H₀
  obtain ⟨H, hH, hActive, B, hBadm, gap, hgap,
    hCompat, hForms, hTotal⟩ := hLaw H₀
  refine ⟨H, hH, hActive, B, hBadm, gap, hgap,
    hCompat, hForms, ?_, ?_⟩
  · have hloc :
        0 ≤ faceCoreMass H * faceWeightedBudgetEntropyFactor B /
          (faceBlockY slack H * gap) := by
      have hm : 0 ≤ faceCoreMass H := by
        unfold faceCoreMass
        apply Finset.sum_nonneg
        intro i _
        by_cases hi : faceCoreIndex H i
        · simp [hi, (positiveFaceWeightedPacket H).weight_nonneg i]
        · simp [hi]
      have he := faceWeightedBudgetEntropyFactor_nonneg B
      positivity
    unfold faceWeightedChenTotalCost at hTotal
    linarith
  · have happ : 0 ≤ faceWeightedBudgetApproximationCost B :=
      faceWeightedBudgetApproximationCost_nonneg B
    unfold faceWeightedChenTotalCost at hTotal
    linarith

/-- Exact equivalence of the weighted two-budget and scalar total-cost forms. -/
theorem weightedScalarCost_iff_weightedSlackEntropyGap :
    CanonicalFaceCoreWeightedScalarCostLaw ↔
      CanonicalFaceCoreWeightedBudgetSlackCofinalEntropyGap :=
  ⟨scalarCost_to_weightedSlackEntropyGap,
    weightedSlackEntropyGap_to_scalarCost⟩

abbrev WA07FaceWeightedScalarResearch : Prop :=
  CanonicalFaceCoreWeightedScalarCostLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
