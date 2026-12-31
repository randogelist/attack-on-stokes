import CollatzDeltaOne.PotentialImprovement.Spine.FactorDerivative

namespace CollatzDeltaOne.PotentialImprovement

theorem analyticFDerivative (D k : ℝ) (hk : 0 < k) :
    HasDerivAt (analyticF D) (-analyticA k/k*analyticF D k) k := by
  have h16 := logDerivativePow _ k _ 16 (ratioFactorDerivative 16 k (by norm_num) hk)
  have h8 := logDerivativePow _ k _ 8 (ratioFactorDerivative 8 k (by norm_num) hk)
  have h4 := logDerivativePow _ k _ 4 (ratioFactorDerivative 4 k (by norm_num) hk)
  have h2 := logDerivativePow _ k _ 2 (ratioFactorDerivative 2 k (by norm_num) hk)
  have h1 := ratioFactorDerivative 1 k (by norm_num) hk
  have h := (((((h16.const_mul D).mul h8).mul h4).mul h2).mul h1)
  unfold analyticF analyticA
  convert h using 1 <;> simp only [one_mul, Nat.cast_ofNat] <;> field_simp <;> ring

end CollatzDeltaOne.PotentialImprovement
