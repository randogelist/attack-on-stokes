import CollatzDeltaOne.PotentialImprovement.Spine.AnalyticUDerivative
import CollatzDeltaOne.PotentialImprovement.Spine.AnalyticFDerivative

namespace CollatzDeltaOne.PotentialImprovement

noncomputable def analyticSlope (C D k : ℝ) : ℝ :=
  analyticF D k / (33*k*analyticU C k)

theorem analyticSlopeDerivative (C D k : ℝ) (hC : 0 < C) (hk : 0 < k) :
    HasDerivAt (analyticSlope C D)
      (analyticSlope C D k/k*((33*k-1)*analyticA k-1)) k := by
  have hu := analyticUDerivative C k hk
  have hf := analyticFDerivative D k hk
  have hp := analyticU_pos C k hC hk
  have hd := ((hasDerivAt_id k).const_mul (33:ℝ)).mul hu
  have hn : 33*k*analyticU C k ≠ 0 := by positivity
  have h := hf.div hd hn
  unfold analyticSlope
  convert h using 1 <;> field_simp [ne_of_gt hk,ne_of_gt hp] <;> ring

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
