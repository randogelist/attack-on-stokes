import CollatzDeltaOne.PotentialImprovement.Spine.FactorDerivative

namespace CollatzDeltaOne.PotentialImprovement

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem analyticFDerivative (D k : ℝ) (hk : 0 < k) :
    HasDerivAt (analyticF D) (-analyticA k/k*analyticF D k) k := by
  have h16 := logDerivativePow _ k _ 16 (ratioFactorDerivative 16 k (by norm_num) hk)
  have h8 := logDerivativePow _ k _ 8 (ratioFactorDerivative 8 k (by norm_num) hk)
  have h4 := logDerivativePow _ k _ 4 (ratioFactorDerivative 4 k (by norm_num) hk)
  have h2 := logDerivativePow _ k _ 2 (ratioFactorDerivative 2 k (by norm_num) hk)
  have h1 := ratioFactorDerivative 1 k (by norm_num) hk
  have h := (((((h16.const_mul D).mul h8).mul h4).mul h2).mul h1)
  unfold analyticF analyticA
  convert h using 1 <;> try rfl
  all_goals try change _ = _
  all_goals try rfl
  all_goals simp only [Pi.mul_apply, Pi.pow_apply, Pi.div_apply, one_mul, Nat.cast_ofNat, zero_mul, zero_sub]
  all_goals field_simp <;> ring

end CollatzDeltaOne.PotentialImprovement
