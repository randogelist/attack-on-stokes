import RiemannHypothesis.Xi.RiemannHypothesisBridge
import Mathlib

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

open OverflowResidueRH

theorem xi_value_one : entireRiemannXi 1 = (1 : ℂ) / 2 := by
  simp [entireRiemannXi]

theorem xi_value_two : entireRiemannXi 2 = (Real.pi : ℂ) / 6 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hgamma : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
    rw [Complex.Gammaℝ_def, neg_div, div_self (two_ne_zero : (2 : ℂ) ≠ 0),
      Complex.cpow_neg_one, Complex.Gamma_one, mul_one]
  have hn : Complex.Gammaℝ 2 ≠ 0 := by
    rw [hgamma]
    exact inv_ne_zero hpi
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [entireRiemannXi_eq_completedRiemannZeta h2 (by norm_num),
    completedRiemannZeta_eq_GammaReal_mul_riemannZeta h2 hn,
    hgamma, riemannZeta_two]
  field_simp [hpi] <;> ring

theorem xi_ratio_lt :
    ‖entireRiemannXi 2‖^2 < (11/10 : ℝ) * ‖entireRiemannXi 1‖^2 := by
  simp only [xi_value_two, xi_value_one, Complex.norm_div,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, norm_one]
  have hsq := mul_lt_mul_of_pos_right Real.pi_lt_d4
    (add_pos Real.pi_pos (by norm_num : (0 : ℝ) < 3.1416))
  linarith only [hsq]

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
