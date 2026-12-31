import CollatzDeltaOne.PotentialImprovement.Spine.LogDerivativeFive
import CollatzDeltaOne.PotentialImprovement.Spine.FactorDerivative

namespace CollatzDeltaOne.PotentialImprovement

set_option backward.isDefEq.respectTransparency false in
theorem factoredFDerivative (D k : ℝ) (hk : 0 < k) :
    HasDerivAt (analyticF D) (-analyticA k/k*analyticF D k) k := by
  have h16 := logDerivativePow _ k _ 16 (ratioFactorDerivative 16 k (by norm_num) hk)
  have h8 := logDerivativePow _ k _ 8 (ratioFactorDerivative 8 k (by norm_num) hk)
  have h4 := logDerivativePow _ k _ 4 (ratioFactorDerivative 4 k (by norm_num) hk)
  have h2 := logDerivativePow _ k _ 2 (ratioFactorDerivative 2 k (by norm_num) hk)
  have h1 := ratioFactorDerivative 1 k (by norm_num) hk
  have h := logDerivativeFive _ _ _ _ _ k _ _ _ _ _ h16 h8 h4 h2 h1
  have he : (16:ℝ)*(-1/(k*(1+16*k))) +
      8*(-1/(k*(1+8*k))) + 4*(-1/(k*(1+4*k))) +
      2*(-1/(k*(1+2*k))) + (-1/(k*(1+k))) = -analyticA k/k := by
    unfold analyticA
    field_simp <;> ring
  have h' := h.const_mul D
  simp only [Nat.cast_ofNat, one_mul, he] at h'
  convert h' using 1 <;> try rfl
  all_goals simp only [analyticF, Pi.mul_apply, one_mul]
  all_goals ring

end CollatzDeltaOne.PotentialImprovement
