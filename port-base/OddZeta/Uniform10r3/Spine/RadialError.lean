import OddZeta.Uniform10r3.Spine.RadialBound

/-! Explicit error for the choice of radius 1 - 1/M. -/
namespace UniformOddZeta.Fourier

theorem radius_pos (M : ℝ) (hM : 2 ≤ M) : 0 < 1 - 1 / M := by
  have hm : 0 < M := by linarith only [hM]
  apply sub_pos.mpr
  rw [div_lt_iff₀ hm]
  linarith only [hM]

theorem neg_log_radius (M : ℝ) (hM : 2 ≤ M) :
    -Real.log (1 - 1 / M) ≤ 2 / M := by
  have hm : 0 < M := by linarith only [hM]
  have hm' : 0 < M - 1 := by linarith only [hM]
  have hl := Real.one_sub_inv_le_log_of_pos (radius_pos M hM)
  have he : (1 - 1 / M)⁻¹ - 1 = 1 / (M - 1) := by
    rw [show 1 - 1 / M = (M - 1) / M by field_simp <;> ring, inv_div]
    field_simp <;> ring
  have hu : 1 / (M - 1) ≤ 2 / M := by
    rw [div_le_div_iff₀ hm' hm]
    linarith only [hM]
  linarith only [hl, he, hu]

theorem radialError_le (K M : ℝ) (hK : 1 ≤ K) (hM : 2 ≤ M) :
    radialError K (1 - 1 / M) ≤
      K * Real.log 4 + 10 * K ^ 2 / M + 2 * K * Real.log M := by
  have hk : 0 ≤ K := by linarith only [hK]
  have hm : 0 < M := by linarith only [hM]
  have hl : Real.log (1 - (1 - 1 / M)) = -Real.log M := by
    rw [sub_sub_cancel, one_div, Real.log_inv]
  have h : K * (K - 1) * (-Real.log (1 - 1 / M)) ≤ K ^ 2 * (2 / M) := by
    calc
      _ ≤ K * (K - 1) * (2 / M) :=
        mul_le_mul_of_nonneg_left (neg_log_radius M hM)
          (mul_nonneg hk (sub_nonneg.mpr hK))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hk]) (by positivity)
  unfold radialError
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (radius_pos M hM).ne', hl, sub_sub_cancel]
  linear_combination h

end UniformOddZeta.Fourier
