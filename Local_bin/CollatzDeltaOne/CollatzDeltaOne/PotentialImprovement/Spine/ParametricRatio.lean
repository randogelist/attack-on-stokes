import CollatzDeltaOne.PotentialImprovement.Spine.ParametricMargin

namespace CollatzDeltaOne.PotentialImprovement

theorem ratioDerivativePositive (k A R : ℝ)
    (hk : (57 : ℝ)/100 ≤ k)
    (hA : 16/(1+16*k) ≤ A) (hR : 0 < R) :
    0 < R * (((33*k-1)*A-1)/k) := by
  have hk' : 0 < k := by linarith
  exact mul_pos hR (div_pos (parametricSlopeMargin k A hk hA) hk')

theorem ratioDerivativeIdentity (k A R : ℝ) (hk : k ≠ 0) :
    R*(33*A-A/k-1/k) = R*(((33*k-1)*A-1)/k) := by
  field_simp [hk] <;> ring

end CollatzDeltaOne.PotentialImprovement
