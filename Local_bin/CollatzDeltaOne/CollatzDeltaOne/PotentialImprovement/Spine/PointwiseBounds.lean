import CollatzDeltaOne.PotentialImprovement.Spine.RetainedSum
import CollatzDeltaOne.PotentialImprovement.Spine.WeightedSlope

namespace CollatzDeltaOne.PotentialImprovement

theorem pointwiseBounds {ι : Type*} (S : Finset ι)
    (w W B C : ι → ℝ) (c fl f fh u uh k : ℝ)
    (hc : 0 ≤ c) (hfl : 0 ≤ fl) (hf : fl ≤ f) (hfh : f ≤ fh)
    (hu : 0 < u) (huh : u ≤ uh) (hk : 0 < k)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hW : ∀ i ∈ S, w i ≤ W i)
    (hB : ∀ i ∈ S, B i ≤ C i) :
    (∑ i ∈ S, w i*max 0 (B i-c*fh)) ≤
      (∑ i ∈ S, W i*max 0 (C i-c*f)) ∧
    c*fl*(∑ i ∈ S, if 0 < B i-c*fh then w i else 0)/(33*k*uh) ≤
      c*f*(∑ i ∈ S, if 0 < C i-c*f then W i else 0)/(33*k*u) := by
  classical
  constructor
  · exact retainedSum S w W B C c f fh hc hfh hw hW hB
  · apply weightedSlope c fl f u uh k _ _ hc hfl hf hu huh hk
    · apply Finset.sum_nonneg
      intro i hi
      split
      · exact hw i hi
      · exact le_rfl
    · exact activeWeightSum S w W B C c f fh hc hfh hw hW hB

end CollatzDeltaOne.PotentialImprovement
