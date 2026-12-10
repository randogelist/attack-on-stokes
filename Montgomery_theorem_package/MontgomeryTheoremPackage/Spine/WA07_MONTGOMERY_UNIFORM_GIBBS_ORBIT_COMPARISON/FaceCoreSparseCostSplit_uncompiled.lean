import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreSparseWeightedBudget_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreWeightedBudgetSpecialization_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Reciprocal face mass omitted by a sparse coordinate budget. -/
noncomputable def faceSparseOmittedMass
    {H : ℕ} (B : FaceCoreSparseBudget H) : ℝ :=
  ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
    if B s = 0 then faceCoreWeightAtZero H s else 0

/-- Finite-Fourier approximation cost on retained sparse coordinates. -/
noncomputable def faceSparseRetainedApproximationCost
    {H : ℕ} (B : FaceCoreSparseBudget H) : ℝ :=
  ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
    if B s = 0 then 0
    else faceChenFixedBudgetError (B s) * faceCoreWeightAtZero H s

theorem faceSparseOmittedMass_nonneg
    {H : ℕ} (B : FaceCoreSparseBudget H) :
    0 ≤ faceSparseOmittedMass B := by
  unfold faceSparseOmittedMass
  apply Finset.sum_nonneg
  intro s _
  by_cases hs : B s = 0
  · simp [hs, faceCoreWeightAtZero,
      (positiveFaceWeightedPacket H).weight_nonneg]
  · simp [hs]

theorem faceSparseRetainedApproximationCost_nonneg
    {H : ℕ} (B : FaceCoreSparseBudget H) :
    0 ≤ faceSparseRetainedApproximationCost B := by
  unfold faceSparseRetainedApproximationCost
  apply Finset.sum_nonneg
  intro s _
  by_cases hs : B s = 0
  · simp [hs]
  · simp only [hs, if_false]
    unfold faceChenFixedBudgetError faceCoreWeightAtZero
    positivity

/-- Exact decomposition of sparse approximation loss. -/
theorem faceSparseBudgetApproximationCost_eq
    {H : ℕ} (B : FaceCoreSparseBudget H) :
    faceSparseBudgetApproximationCost B =
      2 * faceSparseOmittedMass B +
        faceSparseRetainedApproximationCost B := by
  unfold faceSparseBudgetApproximationCost faceSparseOmittedMass
    faceSparseRetainedApproximationCost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : B s = 0
  · simp [hs]
  · simp [hs]

/-- Retained and omitted core mass partition the full core mass exactly. -/
noncomputable def faceSparseRetainedMass
    {H : ℕ} (B : FaceCoreSparseBudget H) : ℝ :=
  ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
    if B s = 0 then 0 else faceCoreWeightAtZero H s

theorem faceSparseRetainedMass_add_omitted
    {H : ℕ} (B : FaceCoreSparseBudget H) :
    faceSparseRetainedMass B + faceSparseOmittedMass B =
      faceCoreMass H := by
  rw [← faceCoreWeightAtZero_sum_eq H]
  unfold faceSparseRetainedMass faceSparseOmittedMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : B s = 0 <;> simp [hs]

/--
Sparse total Chen cost in the transparent three-term form:
omitted deterministic mass + retained Fourier approximation + localization.
-/
theorem faceSparseChenTotalCost_eq_three_terms
    {H slack : ℕ} (B : FaceCoreSparseBudget H) (gap : ℝ) :
    faceSparseChenTotalCost slack B gap =
      2 * faceSparseOmittedMass B +
      faceSparseRetainedApproximationCost B +
      faceCoreMass H * faceSparseBudgetEntropyFactor B /
        (faceBlockY slack H * gap) := by
  unfold faceSparseChenTotalCost
  rw [faceSparseBudgetApproximationCost_eq]
  ring

/--
If no coordinate is omitted, sparse cost reduces exactly to the existing
all-coordinate weighted cost.
-/
theorem faceSparseChenTotalCost_eq_weighted_of_admissible
    {H slack : ℕ} (B : FaceCoreBudget H) (hB : B.Admissible)
    (gap : ℝ) :
    faceSparseChenTotalCost slack B gap =
      faceWeightedChenTotalCost slack B gap := by
  unfold faceSparseChenTotalCost faceWeightedChenTotalCost
  rw [sparseApproximation_eq_weighted_of_admissible B hB,
    sparseEntropy_eq_weighted_of_admissible B hB]

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
