import CX_CUT_UNCONDITIONAL.Spine.Angle
import CX_CUT_UNCONDITIONAL.Spine.Contour

/-! Real part and squared amplitude of the contour coordinate. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction

def czS (z : ℂ) : ℂ := 7 + 13 * (z / (1 - z))

private theorem cz_quot_re (z : ℂ) :
    (z / (1 - z)).re = (z.re - Complex.normSq z) / Complex.normSq (1 - z) := by
  rw [Complex.div_re, ← add_div, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.normSq_apply z]
  ring

private theorem cz_affine_norm (w : ℂ) :
    Complex.normSq (7 + 13 * w) = 49 + 182 * w.re + 169 * Complex.normSq w := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem cz_geometry (t : ℝ) :
    let z := circleMap 0 rad7 t
    (czS z).re = 1 + angleD t ∧
      ‖czS z * (czS z - 1)‖^2 = 84 * angleD t * (1 + 86 * angleD t) := by
  let z := circleMap 0 rad7 t
  have hr : z.re = 6/7 * Real.cos t := circleMap_zero_re rad7 t
  have hn : Complex.normSq z = (6/7 : ℝ)^2 := by
    change Complex.normSq (circleMap 0 rad7 t) = rad7^2
    rw [Complex.normSq_eq_norm_sq, norm_circleMap_zero, sq_abs]
  have hden : Complex.normSq (1 - z) = (85 - 84 * Real.cos t) / 49 := by
    rw [Complex.normSq_sub, Complex.normSq_one, one_mul, Complex.conj_re, hr, hn]
    ring
  have hd : 85 - 84 * Real.cos t ≠ 0 := ne_of_gt (by linarith only [Real.cos_le_one t])
  have hqr : (z / (1 - z)).re = (42 * Real.cos t - 36) / (85 - 84 * Real.cos t) := by
    rw [cz_quot_re, hr, hn, hden, div_div_eq_mul_div]
    ring
  have hqn : Complex.normSq (z / (1 - z)) = 36 / (85 - 84 * Real.cos t) := by
    rw [Complex.normSq_div, hn, hden, div_div_eq_mul_div]
    ring
  have hre : (czS z).re = 1 + angleD t := by
    rw [czS, Complex.add_re, Complex.mul_re, hqr, angleD]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    field_simp [hd] <;> ring
  have hsq : Complex.normSq (czS z) = 1 + 86 * angleD t := by
    rw [czS, cz_affine_norm, hqr, hqn, angleD]
    field_simp [hd] <;> ring
  refine ⟨hre, ?_⟩
  change ‖czS z * (czS z - 1)‖^2 = _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mul, Complex.normSq_sub,
    Complex.normSq_one, map_one, mul_one, hre, hsq]
  ring

end CutConstruction
end
