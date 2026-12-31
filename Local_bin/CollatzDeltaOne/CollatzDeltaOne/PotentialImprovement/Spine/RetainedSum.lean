import CollatzDeltaOne.PotentialImprovement.Spine.RetainedFloorSound

namespace CollatzDeltaOne.PotentialImprovement

theorem retainedSum {ι : Type*} (S : Finset ι)
    (w W B C : ι → ℝ) (c f fh : ℝ)
    (hc : 0 ≤ c) (hf : f ≤ fh)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hW : ∀ i ∈ S, w i ≤ W i)
    (hB : ∀ i ∈ S, B i ≤ C i) :
    (∑ i ∈ S, w i * max 0 (B i-c*fh)) ≤
      ∑ i ∈ S, W i * max 0 (C i-c*f) := by
  apply Finset.sum_le_sum
  intro i hi
  have hb : B i-c*fh ≤ C i-c*f := by
    have h := mul_le_mul_of_nonneg_left hf hc
    linarith [hB i hi]
  exact weightedBracketLower _ _ _ _
    (hw i hi) (le_max_left _ _) (hW i hi)
    (max_le_max le_rfl hb)

end CollatzDeltaOne.PotentialImprovement
