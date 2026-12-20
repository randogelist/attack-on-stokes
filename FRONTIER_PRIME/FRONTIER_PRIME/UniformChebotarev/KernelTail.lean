import FRONTIER_PRIME.UniformChebotarev.Kernel

/-! Integrating each translated complex power gives a second divisor z + 1.
Both divisors have norm at least the absolute imaginary part. -/

namespace FrontierPrime.UC
set_option autoImplicit false

noncomputable def endpointDiff (x : ℝ) (z : ℂ) : ℂ :=
  ((x + 1 : ℝ) : ℂ) ^ (z + 1) - (x : ℂ) ^ (z + 1)

private theorem translated_cpow (x : ℝ) {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in (0 : ℝ)..1, ((x + t : ℝ) : ℂ) ^ z) = endpointDiff x z / (z + 1) := by
  unfold endpointDiff
  rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => (t : ℂ) ^ z) x,
    add_zero, integral_cpow (r := z) (Or.inl (by linarith : -1 < z.re))]

theorem kernel_endpoints (v : ℕ) {z : ℂ} (hz : 0 < z.re) :
    kernel v z = (endpointDiff (v : ℝ) z - endpointDiff 1 z) / ((z + 1) * z) := by
  have hc (x : ℝ) : Continuous (fun t : ℝ => ((x + t : ℝ) : ℂ) ^ z) :=
    (Complex.continuous_ofReal_cpow_const hz).comp
      (show Continuous (fun t : ℝ => x + t) from continuous_const.add continuous_id)
  unfold kernel
  rw [intervalIntegral.integral_div z, intervalIntegral.integral_sub
    ((hc (v : ℝ)).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    ((hc 1).intervalIntegrable (μ := MeasureTheory.volume) 0 1),
    translated_cpow (v : ℝ) hz, translated_cpow 1 hz, ← sub_div, div_div]

private theorem endpoint_bound {v x : ℝ} (hv : 2 ≤ v) (hx : 1 ≤ x) (hxv : x ≤ v)
    {z : ℂ} (hz : z.re = (1 : ℝ) / 2) :
    ‖endpointDiff x z‖ ≤ 8 * Real.sqrt v * v := by
  have hv0 : 0 ≤ v := by linarith
  have hpow (y : ℝ) (hy : 0 < y) (hu : y ≤ 2 * v) :
      ‖(y : ℂ) ^ (z + 1)‖ ≤ 4 * Real.sqrt v * v := by
    have hs : Real.sqrt y ≤ 2 * Real.sqrt v := by
      apply (Real.sqrt_le_left (by positivity : 0 ≤ 2 * Real.sqrt v)).mpr
      rw [mul_pow, Real.sq_sqrt hv0]
      linarith
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy (z + 1), Complex.add_re, Complex.one_re,
      hz, Real.rpow_add_one hy.ne', ← Real.sqrt_eq_rpow]
    calc
      _ ≤ (2 * Real.sqrt v) * (2 * v) := mul_le_mul hs hu hy.le (by positivity)
      _ = _ := by ring
  unfold endpointDiff
  calc
    _ ≤ 4 * Real.sqrt v * v + 4 * Real.sqrt v * v :=
      (norm_sub_le _ _).trans (add_le_add (hpow (x + 1) (by linarith) (by linarith))
        (hpow x (by linarith) (by linarith)))
    _ = _ := by ring

theorem kernel_tail {v : ℕ} (hv : 2 ≤ v) {z : ℂ} (hz : z.re = (1 : ℝ) / 2)
    (him : (v : ℝ) ≤ |z.im|) :
    ‖kernel v z‖ ≤ 16 * Real.sqrt (v : ℝ) * (v : ℝ) / z.im ^ 2 := by
  have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have h1 : (1 : ℝ) ≤ v := by linarith
  have hpos : 0 < z.im ^ 2 := by
    rw [← sq_abs]
    exact pow_pos (by linarith) 2
  have hden : z.im ^ 2 ≤ ‖z + 1‖ * ‖z‖ := by
    have hplus : |z.im| ≤ ‖z + 1‖ := by
      simpa only [Complex.add_im, Complex.one_im, add_zero] using Complex.abs_im_le_norm (z + 1)
    rw [← sq_abs, pow_two]
    exact mul_le_mul hplus (Complex.abs_im_le_norm z) (abs_nonneg _) (norm_nonneg _)
  have hnum : ‖endpointDiff (v : ℝ) z - endpointDiff 1 z‖ ≤
      16 * Real.sqrt (v : ℝ) * (v : ℝ) := by
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add (endpoint_bound hvR h1 le_rfl hz)
      (endpoint_bound hvR le_rfl h1 hz)).trans (le_of_eq (by ring))
  rw [kernel_endpoints v (by linarith : 0 < z.re), norm_div, norm_mul]
  exact (div_le_div_of_nonneg_right hnum
    (mul_nonneg (norm_nonneg (z + 1)) (norm_nonneg z))).trans
    (div_le_div_of_nonneg_left (by positivity) hpos hden)

end FrontierPrime.UC
