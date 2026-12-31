import CollatzDeltaOne.PotentialImprovement.Spine.LogDerivativeFive
import CollatzDeltaOne.PotentialImprovement.Spine.FactorDerivative

namespace CollatzDeltaOne.PotentialImprovement

set_option backward.isDefEq.respectTransparency false in
theorem logDerivativeReciprocal (q : ℝ → ℝ) (C k a : ℝ)
    (hq : HasDerivAt q (a*q k) k) (hn : q k ≠ 0) :
    HasDerivAt (fun x => C/q x) (-a*(C/q k)) k := by
  have h := (hasDerivAt_const k C).div hq hn
  have he : (0*q k-C*(a*q k))/(q k)^2 = -a*(C/q k) := by
    field_simp [hn] <;> ring
  rw [he] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem factoredUDerivative (C k : ℝ) (hk : 0 < k) :
    HasDerivAt (analyticU C) (-33*analyticA k*analyticU C k) k := by
  have h16 := linearFactorDerivative 16 k (by norm_num) hk
  have h8 := linearFactorDerivative 8 k (by norm_num) hk
  have h4 := linearFactorDerivative 4 k (by norm_num) hk
  have h2 := linearFactorDerivative 2 k (by norm_num) hk
  have h1 := linearFactorDerivative 1 k (by norm_num) hk
  have h := logDerivativeFive _ _ _ _ _ k _ _ _ _ _ h16 h8 h4 h2 h1
  have hq : HasDerivAt (fun x : ℝ => (1+16*x)*(1+8*x)*(1+4*x)*(1+2*x)*(1+x))
      (analyticA k*((1+16*k)*(1+8*k)*(1+4*k)*(1+2*k)*(1+k))) k := by
    simpa only [analyticA, one_mul] using h
  have hp := logDerivativePow _ k _ 33 hq
  have hn : (((1+16*k)*(1+8*k)*(1+4*k)*(1+2*k)*(1+k))^33) ≠ 0 := by positivity
  have hr := logDerivativeReciprocal _ C k _ hp hn
  have he : -((33:ℝ)*analyticA k) = -33*analyticA k := by ring
  unfold analyticU
  simp only [Nat.cast_ofNat, he] at hr
  exact hr

end CollatzDeltaOne.PotentialImprovement
