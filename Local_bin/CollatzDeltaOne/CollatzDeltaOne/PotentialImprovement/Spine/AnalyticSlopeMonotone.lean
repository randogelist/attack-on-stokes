import CollatzDeltaOne.PotentialImprovement.Spine.AnalyticSlope

namespace CollatzDeltaOne.PotentialImprovement

theorem analyticSlopeMonotone (C D a b : ℝ)
    (hC : 0 < C) (hD : 0 < D)
    (ha : (57:ℝ)/100 ≤ a) (hab : a ≤ b) :
    analyticSlope C D a ≤ analyticSlope C D b := by
  have hd : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (analyticSlope C D) x := by
    intro x hx
    have hx' : 0 < x := by linarith [hx.1]
    exact (analyticSlopeDerivative C D x hC hx').differentiableAt
  have hc : ContinuousOn (analyticSlope C D) (Set.Icc a b) := by
    intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (by
      rw [interior_Icc]
      intro x hx
      exact (hd x ⟨hx.1.le,hx.2.le⟩).differentiableWithinAt)
    (by
      rw [interior_Icc]
      intro x hx
      exact (analyticSlopeDerivative_pos C D x hC hD (ha.trans hx.1.le)).le)
  exact hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

end CollatzDeltaOne.PotentialImprovement
