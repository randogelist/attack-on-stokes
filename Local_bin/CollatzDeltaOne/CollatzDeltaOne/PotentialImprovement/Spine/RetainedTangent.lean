import CollatzDeltaOne.PotentialImprovement.Spine.Directed

namespace CollatzDeltaOne.PotentialImprovement

theorem retainedTangent (c B F0 F1 m d : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hF : F1 ≤ F0-m*d) (ha : 0 ≤ B-c*F0) :
    max 0 (B-c*F0) + c*m*d ≤ max 0 (B-c*F1) := by
  rw [max_eq_right ha]
  have h := mul_le_mul_of_nonneg_left hF hc
  have hh : B-c*F0+c*m*d ≤ B-c*F1 := by linarith
  exact hh.trans (le_max_right _ _)

theorem inactiveTangent (c B F0 F1 : ℝ)
    (ha : B-c*F0 ≤ 0) :
    max 0 (B-c*F0) ≤ max 0 (B-c*F1) := by
  rw [max_eq_left ha]
  exact le_max_left _ _

end CollatzDeltaOne.PotentialImprovement
