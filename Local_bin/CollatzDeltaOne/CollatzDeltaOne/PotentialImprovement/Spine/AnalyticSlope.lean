import CollatzDeltaOne.PotentialImprovement.Spine.FactoredUDerivative
import CollatzDeltaOne.PotentialImprovement.Spine.FactoredFDerivative

namespace CollatzDeltaOne.PotentialImprovement

noncomputable def analyticSlope (C D k : ℝ) : ℝ :=
  analyticF D k / (33*k*analyticU C k)

set_option backward.isDefEq.respectTransparency false in
theorem analyticSlopeDerivative (C D k : ℝ) (hC : 0 < C) (hk : 0 < k) :
    HasDerivAt (analyticSlope C D)
      (analyticSlope C D k/k*((33*k-1)*analyticA k-1)) k := by
  have hu := factoredUDerivative C k hk
  have hf := factoredFDerivative D k hk
  have hp := analyticU_pos C k hC hk
  have hd := ((hasDerivAt_id k).const_mul (33:ℝ)).mul hu
  have hn : 33*k*analyticU C k ≠ 0 := by positivity
  have h := hf.div hd hn
  have he : ((-analyticA k/k*analyticF D k)*(33*k*analyticU C k) -
      analyticF D k*(33*1*analyticU C k+33*k*(-33*analyticA k*analyticU C k))) /
      (33*k*analyticU C k)^2 =
      analyticSlope C D k/k*((33*k-1)*analyticA k-1) := by
    unfold analyticSlope
    field_simp [ne_of_gt hk,ne_of_gt hp] <;> ring
  rw [← he]
  unfold analyticSlope
  exact h

theorem analyticSlopeDerivative_pos (C D k : ℝ)
    (hC : 0 < C) (hD : 0 < D) (hk : (57:ℝ)/100 ≤ k) :
    0 < deriv (analyticSlope C D) k := by
  have hk' : 0 < k := by linarith
  rw [(analyticSlopeDerivative C D k hC hk').deriv]
  have hm := parametricSlopeMargin k (analyticA k) hk (analyticA_first k hk')
  have hu := analyticU_pos C k hC hk'
  have hf := analyticF_pos D k hD hk'
  unfold analyticSlope
  positivity

end CollatzDeltaOne.PotentialImprovement
