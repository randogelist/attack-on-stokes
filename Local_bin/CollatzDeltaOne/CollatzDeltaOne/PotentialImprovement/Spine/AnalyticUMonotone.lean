import CollatzDeltaOne.PotentialImprovement.Spine.FactoredUDerivative
import CollatzDeltaOne.PotentialImprovement.Spine.ParametricSupport

namespace CollatzDeltaOne.PotentialImprovement

theorem analyticU_deriv_nonpos (C k : ℝ) (hC : 0 < C) (hk : 0 < k) :
    deriv (analyticU C) k ≤ 0 := by
  rw [(factoredUDerivative C k hk).deriv]
  have hA : 0 ≤ analyticA k :=
    (show 0 ≤ (16:ℝ)/(1+16*k) by positivity).trans (analyticA_first k hk)
  have hu := analyticU_pos C k hC hk
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hA) hu.le

theorem analyticU_antitone (C a b : ℝ) (hC : 0 < C)
    (ha : 0 < a) (hab : a ≤ b) :
    analyticU C b ≤ analyticU C a := by
  have hd : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (analyticU C) x := by
    intro x hx
    exact (factoredUDerivative C x (ha.trans_le hx.1)).differentiableAt
  have hc : ContinuousOn (analyticU C) (Set.Icc a b) := by
    intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
    (by rw [interior_Icc]; intro x hx; exact (hd x ⟨hx.1.le,hx.2.le⟩).differentiableWithinAt)
    (by rw [interior_Icc]; intro x hx; exact analyticU_deriv_nonpos C x hC (ha.trans hx.1))
  exact hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

end CollatzDeltaOne.PotentialImprovement
