import CollatzDeltaOne.PotentialImprovement.Spine.Directed

namespace CollatzDeltaOne.PotentialImprovement

theorem parametricSlopeMargin (k A : ℝ)
    (hk : (57 : ℝ)/100 ≤ k)
    (hA : 16/(1+16*k) ≤ A) :
    0 < (33*k-1)*A-1 := by
  have hd : 0 < 1+16*k := by linarith
  have hc : 0 ≤ 33*k-1 := by linarith
  have hsmall : 1 < (33*k-1)*(16/(1+16*k)) := by
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hd).2
    linarith
  have hm := mul_le_mul_of_nonneg_left hA hc
  linarith

end CollatzDeltaOne.PotentialImprovement
