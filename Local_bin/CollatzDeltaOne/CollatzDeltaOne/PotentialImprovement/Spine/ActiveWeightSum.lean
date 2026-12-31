import CollatzDeltaOne.PotentialImprovement.Spine.ActiveSelection

namespace CollatzDeltaOne.PotentialImprovement

theorem activeWeightSum {ι : Type*} (S : Finset ι)
    (w W B C : ι → ℝ) (c f fh : ℝ)
    (hc : 0 ≤ c) (hf : f ≤ fh)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hW : ∀ i ∈ S, w i ≤ W i)
    (hB : ∀ i ∈ S, B i ≤ C i) :
    (∑ i ∈ S, if 0 < B i-c*fh then w i else 0) ≤
      ∑ i ∈ S, if 0 < C i-c*f then W i else 0 := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left hf hc
  by_cases ha : 0 < B i-c*fh
  · have hb : 0 < C i-c*f := by linarith [hB i hi]
    simp only [if_pos ha,if_pos hb]
    exact hW i hi
  · rw [if_neg ha]
    split
    · exact (hw i hi).trans (hW i hi)
    · exact le_rfl

end CollatzDeltaOne.PotentialImprovement
