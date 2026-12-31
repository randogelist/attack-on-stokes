import CollatzDeltaOne.PotentialImprovement.Spine.FactorDerivative

namespace CollatzDeltaOne.PotentialImprovement

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem analyticUDerivative (C k : ℝ) (hk : 0 < k) :
    HasDerivAt (analyticU C) (-33*analyticA k*analyticU C k) k := by
  have h16 := linearFactorDerivative 16 k (by norm_num) hk
  have h8 := linearFactorDerivative 8 k (by norm_num) hk
  have h4 := linearFactorDerivative 4 k (by norm_num) hk
  have h2 := linearFactorDerivative 2 k (by norm_num) hk
  have h1 := linearFactorDerivative 1 k (by norm_num) hk
  have h := ((((h16.mul h8).mul h4).mul h2).mul h1).pow 33
  have hn : ((1+16*k)*(1+8*k)*(1+4*k)*(1+2*k)*(1+1*k))^33 ≠ 0 := by positivity
  have hq := (hasDerivAt_const k C).div h hn
  unfold analyticU analyticA
  convert hq using 1 <;> try rfl
  all_goals simp only [Pi.mul_apply, Pi.pow_apply, Pi.div_apply, one_mul, Nat.cast_ofNat, zero_mul, zero_sub]
  all_goals field_simp <;> ring

end CollatzDeltaOne.PotentialImprovement
