import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreSparseIndependentGM_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
A sparse budget with one common positive coefficient cutoff M on every retained
coordinate and zero on omitted coordinates.
-/
def FaceSparseCommonBudgetAt
    {H : ℕ} (B : FaceCoreSparseBudget H) (M : ℕ) : Prop :=
  0 < M ∧ ∀ s, B s = 0 ∨ B s = M

/--
For a common retained budget M, the GM quadratic approximation cost is exactly
the retained face mass times the universal M^{-2} factor.
-/
theorem faceGMSparseQuadraticCost_eq_commonBudget
    {H M : ℕ} {B : FaceCoreSparseBudget H}
    (hB : FaceSparseCommonBudgetAt B M) :
    faceGMSparseQuadraticCost B =
      (Real.pi ^ 4 / 8) *
        faceSparseRetainedMass B / (M : ℝ) ^ 2 := by
  rcases hB with ⟨hM, hB⟩
  have hMr : (M : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hM)
  unfold faceGMSparseQuadraticCost faceSparseRetainedMass
  rw [← Finset.mul_sum]
  congr 1
  calc
    ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        (if B s = 0 then 0
         else faceCoreWeightAtZero H s / (B s : ℝ) ^ 2)
      =
      ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        (if B s = 0 then 0
         else faceCoreWeightAtZero H s / (M : ℝ) ^ 2) := by
          apply Finset.sum_congr rfl
          intro s _
          rcases hB s with hs | hs
          · simp [hs]
          · simp [hs]
    _ =
      (∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        if B s = 0 then 0 else faceCoreWeightAtZero H s) /
        (M : ℝ) ^ 2 := by
          rw [Finset.sum_div]
    _ = _ := by rfl

/--
Transparent three-term formula for the dimension-free GM sparse cost under a
common retained budget.
-/
theorem faceGMSparseTotalCost_eq_commonBudget
    {H slack M : ℕ} {B : FaceCoreSparseBudget H} {gap : ℝ}
    (hB : FaceSparseCommonBudgetAt B M) :
    faceGMSparseTotalCost slack B gap =
      2 * faceSparseOmittedMass B +
      (Real.pi ^ 4 / 8) * faceSparseRetainedMass B / (M : ℝ) ^ 2 +
      2 * Real.pi ^ 3 * faceSparseRetainedMass B /
        (faceBlockY slack H * gap) := by
  unfold faceGMSparseTotalCost
  rw [faceGMSparseQuadraticCost_eq_commonBudget hB]

/--
Structured mass-carrying bounded-independence witness.

The research content is now explicit:
  * omitted reciprocal mass;
  * one finite common coefficient budget M;
  * bounded independence at that budget;
  * one positive nonzero-form gap.
-/
structure FaceMassCarryingIndependentWitness
    (slack H M : ℕ) where
  budget : FaceCoreSparseBudget H
  commonBudget : FaceSparseCommonBudgetAt budget M
  gap : ℝ
  gap_pos : 0 < gap
  localization :
    2 * Real.pi ≤ faceBlockY slack H * gap
  independent :
    ∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
      FaceCoreModeWithinSparseBudget budget k →
      (∃ s, k s ≠ 0) →
      gap ≤ |faceCoreLinearForm H k|

/--
Normalized transparent GM cost of a mass-carrying bounded-independent witness.
-/
noncomputable def FaceMassCarryingIndependentWitness.cost
    {slack H M : ℕ}
    (W : FaceMassCarryingIndependentWitness slack H M) : ℝ :=
  2 * faceSparseOmittedMass W.budget +
  (Real.pi ^ 4 / 8) * faceSparseRetainedMass W.budget / (M : ℝ) ^ 2 +
  2 * Real.pi ^ 3 * faceSparseRetainedMass W.budget /
    (faceBlockY slack H * W.gap)

/-- The structured cost is exactly the GM sparse total cost. -/
theorem FaceMassCarryingIndependentWitness.cost_eq_gm
    {slack H M : ℕ}
    (W : FaceMassCarryingIndependentWitness slack H M) :
    W.cost = faceGMSparseTotalCost slack W.budget W.gap := by
  rw [faceGMSparseTotalCost_eq_commonBudget W.commonBudget]
  rfl

/--
A structured witness with small normalized cost is directly a GM hybrid face
witness.
-/
theorem massCarryingIndependent_to_gmWitness
    {slack H M : ℕ} {η : ℝ}
    (W : FaceMassCarryingIndependentWitness slack H M)
    (hcost : W.cost ≤ η * (faceLogScale H) ^ 2) :
    FaceCoreSparseGMWitness slack H η := by
  refine ⟨W.budget, W.gap, W.gap_pos, W.localization, W.independent, ?_⟩
  rw [← W.cost_eq_gm]
  exact hcost

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
