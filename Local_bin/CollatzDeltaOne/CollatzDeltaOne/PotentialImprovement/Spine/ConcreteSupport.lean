import CollatzDeltaOne.PotentialImprovement.Spine.AnalyticSlopeMonotone
import CollatzDeltaOne.PotentialImprovement.Spine.SupportAssembly

namespace CollatzDeltaOne.PotentialImprovement

theorem concreteSupport (C D a b : ℝ)
    (hC : 0 < C) (hD : 0 < D)
    (ha : (57:ℝ)/100 ≤ a) (hab : a ≤ b) :
    analyticF D b ≤ analyticF D a +
      analyticSlope C D a * (analyticU C b - analyticU C a) := by
  apply supportAssembly (analyticU C) (analyticF D) (analyticSlope C D) a b hab
  · intro x hx
    have hk : 0 < x := by linarith [hx.1]
    have h := factoredUDerivative C x hk
    rw [h.deriv]
    exact h
  · intro x hx
    have hk : 0 < x := by linarith [hx.1]
    have hu := analyticU_pos C x hC hk
    rw [(factoredUDerivative C x hk).deriv]
    have he : -33*analyticA x*analyticU C x*analyticSlope C D x =
        -analyticA x/x*analyticF D x := by
      unfold analyticSlope
      field_simp [ne_of_gt hk,ne_of_gt hu] <;> ring
    rw [he]
    exact factoredFDerivative D x hk
  · intro x hx
    have hk : 0 < x := by linarith [hx.1]
    rw [(factoredUDerivative C x hk).deriv]
    have hu := analyticU_pos C x hC hk
    have hA : 0 ≤ analyticA x := by
      have h := analyticA_first x hk
      have hp : 0 ≤ (16:ℝ)/(1+16*x) := by positivity
      exact hp.trans h
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [mul_nonneg (show (0:ℝ) ≤ 33 by norm_num) hA]) hu.le
  · intro x hx
    exact analyticSlopeMonotone C D a x hC hD ha hx.1

end CollatzDeltaOne.PotentialImprovement
