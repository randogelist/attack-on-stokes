import CollatzDeltaOne.PotentialImprovement.Spine.Directed

namespace CollatzDeltaOne.PotentialImprovement

theorem activeSelection (B c fl f fh : ℝ)
    (hc : 0 ≤ c) (hlo : fl ≤ f) (hhi : f ≤ fh) :
    max 0 (B-c*fh) ≤ max 0 (B-c*f) := by
  apply max_le_max le_rfl
  have h := mul_le_mul_of_nonneg_left hhi hc
  linarith

theorem selectedActive (B c f fh : ℝ)
    (hc : 0 ≤ c) (hhi : f ≤ fh)
    (ha : 0 < B-c*fh) : 0 < B-c*f := by
  have h := mul_le_mul_of_nonneg_left hhi hc
  linarith

theorem slopeEnclosure (c fl f u uh k : ℝ)
    (hc : 0 ≤ c) (hfl : 0 ≤ fl) (hf : fl ≤ f)
    (hu : 0 < u) (huh : u ≤ uh) (hk : 0 < k) :
    c*fl/(33*k*uh) ≤ c*f/(33*k*u) := by
  have hh : 0 < uh := hu.trans_le huh
  have hd : 0 < 33*k*u := by positivity
  have hd' : 0 < 33*k*uh := by positivity
  have hn : c*fl ≤ c*f := mul_le_mul_of_nonneg_left hf hc
  have hden : 33*k*u ≤ 33*k*uh :=
    mul_le_mul_of_nonneg_left huh (by positivity)
  exact (div_le_div_of_nonneg_left (mul_nonneg hc hfl) hd hden).trans
    (div_le_div_of_nonneg_right hn hd.le)

end CollatzDeltaOne.PotentialImprovement
