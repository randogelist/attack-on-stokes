import CollatzDeltaOne.PotentialImprovement.Spine.OrdinaryScalar

namespace CollatzDeltaOne.PotentialImprovement

theorem ordinaryEndpoint (I delta : ℝ)
    (hI : (363105920000000000000000000 : ℝ) ≤ I)
    (hTransfer : I * (6 * (4929515123799 : ℝ)^3 *
      4517973850326^2 * 3^531) / ordinaryDenominator ≤ delta) :
    (34379266 : ℝ)/10^16342 < delta := by
  have hd : 0 < (ordinaryDenominator : ℝ) := by
    exact_mod_cast (show 0 < ordinaryDenominator by
      unfold ordinaryDenominator
      positivity)
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hI
      (show 0 ≤ (6 : ℝ)*4929515123799^3*4517973850326^2*3^531 by positivity))
    hd.le
  have hn : (ordinaryNumerator : ℝ) =
      (363105920000000000000000000 : ℝ) *
        (6 * (4929515123799 : ℝ)^3 * 4517973850326^2 * 3^531) := by
    unfold ordinaryNumerator
    push_cast
    ring
  rw [← hn] at hm
  exact ordinaryScalarReal.trans_le (hm.trans hTransfer)

end CollatzDeltaOne.PotentialImprovement
