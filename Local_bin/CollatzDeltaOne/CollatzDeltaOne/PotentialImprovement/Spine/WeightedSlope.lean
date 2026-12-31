import CollatzDeltaOne.PotentialImprovement.Spine.ActiveWeightSum

namespace CollatzDeltaOne.PotentialImprovement

theorem weightedSlope (c fl f u uh k w W : ℝ)
    (hc : 0 ≤ c) (hfl : 0 ≤ fl) (hf : fl ≤ f)
    (hu : 0 < u) (huh : u ≤ uh) (hk : 0 < k)
    (hw : 0 ≤ w) (hW : w ≤ W) :
    c*fl*w/(33*k*uh) ≤ c*f*W/(33*k*u) := by
  have hs := slopeEnclosure c fl f u uh k hc hfl hf hu huh hk
  have huh' : 0 < uh := hu.trans_le huh
  have hnon : 0 ≤ c*fl/(33*k*uh) := by positivity
  have h := mul_le_mul hs hW hw (hnon.trans hs)
  calc
    _ = (c*fl/(33*k*uh))*w := by ring
    _ ≤ (c*f/(33*k*u))*W := h
    _ = _ := by ring

end CollatzDeltaOne.PotentialImprovement
