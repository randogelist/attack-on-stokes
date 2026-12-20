import RHRed.Box

/-! Integration of a single zero term under a bound at the upper endpoint. -/

noncomputable section
namespace RHRed.Box

private theorem continuous_wave {z : ℂ} (hz : 0 < z.re) : Continuous (wave z) := by
  change Continuous (fun u : ℝ => (mult z : ℂ) * ((u : ℂ) ^ z / z))
  exact continuous_const.mul ((Complex.continuous_ofReal_cpow_const hz).div_const z)

theorem wave_integrable {z : ℂ} (hz : 0 < z.re) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => (wave z u).re) MeasureTheory.volume a b :=
  (Complex.continuous_re.comp (continuous_wave hz)).intervalIntegrable a b

private theorem endpoint_le {z : ℂ} (hz : 0 < z.re) {u X : ℝ}
    (hu : 0 < u) (huX : u ≤ X) (hcap : X ^ z.re ≤ 2 * Real.sqrt X) :
    ‖(u : ℂ) ^ (z + 1)‖ ≤ 2 * (X * Real.sqrt X) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.add_re, Complex.one_re]
  calc
    _ ≤ X ^ (z.re + 1) := Real.rpow_le_rpow hu.le huX (by linarith)
    _ = X ^ z.re * X := by rw [Real.rpow_add (hu.trans_le huX), Real.rpow_one]
    _ ≤ (2 * Real.sqrt X) * X := mul_le_mul_of_nonneg_right hcap (hu.le.trans huX)
    _ = _ := by ring

theorem integral_wave_le {z : ℂ} (hz : 0 < z.re) {T X : ℝ} (hT : 2 ≤ T) (hTX : T ≤ X)
    (hcap : X ^ z.re ≤ 2 * Real.sqrt X) :
    (∫ u in T..X, (wave z u).re) ≤ 4 * (X * Real.sqrt X) * weight z := by
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := hT0.trans_le hTX
  have hdiff : ‖(X : ℂ) ^ (z + 1) - (T : ℂ) ^ (z + 1)‖ ≤
      4 * (X * Real.sqrt X) := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [endpoint_le hz hX0 le_rfl hcap, endpoint_le hz hT0 hTX hcap]
  have hint : IntervalIntegrable (wave z) MeasureTheory.volume T X :=
    (continuous_wave hz).intervalIntegrable T X
  have hre : (∫ u in T..X, (wave z u).re) = (∫ u in T..X, wave z u).re :=
    Complex.reCLM.intervalIntegral_comp_comm hint
  have hcalc : (∫ u in T..X, wave z u) =
      (mult z : ℂ) * ((((X : ℂ) ^ (z + 1) - (T : ℂ) ^ (z + 1)) / (z + 1)) / z) := by
    unfold wave
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      integral_cpow (r := z) (Or.inl (by linarith))]
  rw [hre, hcalc]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_of_nonneg (mult_nonneg z), norm_div, norm_div]
  calc
    _ ≤ mult z * ((4 * (X * Real.sqrt X) / ‖z + 1‖) / ‖z‖) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hdiff (norm_nonneg _)) (norm_nonneg _)) (mult_nonneg z)
    _ = _ := by
      simp only [weight, div_eq_mul_inv]
      ac_rfl

end RHRed.Box
end
