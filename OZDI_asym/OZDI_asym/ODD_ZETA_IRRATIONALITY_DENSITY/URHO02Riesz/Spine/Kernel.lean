import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The four terms give the closed form of the paired first Riesz kernel.
Keep the constant terms paired to retain quadratic decay with height.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

def pairedKernel (x : ℝ) (z : ℂ) : ℂ :=
  (x : ℂ)^z / (z * (z + 1)) - (x : ℂ)^(z - 2) / ((z - 2) * (z - 1)) +
    2 / (z * (z - 2)) - (2 / (x : ℂ)) / ((z + 1) * (z - 1))

private theorem product_lower {u v : ℂ} {t : ℝ}
    (hu : 1 + t^2 ≤ 4 * ‖u‖^2) (hv : 1 + t^2 ≤ 4 * ‖v‖^2) :
    1 + t^2 ≤ 4 * ‖u * v‖ := by
  rw [norm_mul]
  rcases le_total ‖u‖ ‖v‖ with h | h
  · rw [sq ‖u‖] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (norm_nonneg u)) (by norm_num))
  · rw [sq ‖v‖] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (norm_nonneg v)) (by norm_num))

private theorem quotient_bound {y w : ℂ} {B t : ℝ}
    (hy : ‖y‖ ≤ B) (hw : 1 + t^2 ≤ 4 * ‖w‖) :
    ‖y / w‖ ≤ (4 * B) / (1 + t^2) := by
  have hp : 0 < ‖w‖ := by linarith [sq_nonneg t]
  rw [norm_div, div_le_div_iff₀ hp (by positivity)]
  calc
    _ ≤ ‖y‖ * (4 * ‖w‖) := mul_le_mul_of_nonneg_left hw (norm_nonneg y)
    _ = 4 * ‖y‖ * ‖w‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (by norm_num)) hp.le

/-- All four shifted factors stay at least 1/2 away from zero in their
real coordinate. The same estimate includes a zero of ordinate zero. -/
theorem pairedKernel_bound {x : ℝ} (hx : 1 ≤ x) {z : ℂ} (hz : z.re = 1/2) :
    ‖pairedKernel x z‖ ≤ (24 * x ^ ((1 : ℝ)/2)) / (1 + z.im^2) := by
  have h₀ : 1 + z.im^2 ≤ 4 * ‖z‖^2 := by
    have h := Complex.sq_norm_sub_sq_im z
    rw [hz] at h
    linarith only [h, sq_nonneg z.im]
  have h₁ : 1 + z.im^2 ≤ 4 * ‖z + 1‖^2 := by
    have h := Complex.sq_norm_sub_sq_im (z + 1)
    rw [Complex.add_im, Complex.one_im, add_zero, Complex.add_re, Complex.one_re, hz] at h
    linarith only [h, sq_nonneg z.im]
  have hm₁ : 1 + z.im^2 ≤ 4 * ‖z - 1‖^2 := by
    have h := Complex.sq_norm_sub_sq_im (z - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero, Complex.sub_re, Complex.one_re, hz] at h
    linarith only [h, sq_nonneg z.im]
  have hm₂ : 1 + z.im^2 ≤ 4 * ‖z - 2‖^2 := by
    have h := Complex.sq_norm_sub_sq_im (z - 2)
    rw [Complex.sub_im, Complex.im_ofNat, sub_zero, Complex.sub_re, Complex.re_ofNat, hz] at h
    linarith only [h, sq_nonneg z.im]
  have hp : 0 < x := zero_lt_one.trans_le hx
  have ha : ‖(x : ℂ)^z‖ ≤ x ^ ((1 : ℝ)/2) := by
    exact le_of_eq (by rw [Complex.norm_cpow_eq_rpow_re_of_pos hp, hz])
  have hb : ‖(x : ℂ)^(z - 2)‖ ≤ x ^ ((1 : ℝ)/2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.sub_re, Complex.re_ofNat, hz]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hc : ‖(2 : ℂ)‖ ≤ 2 * x ^ ((1 : ℝ)/2) := by
    rw [Complex.norm_two]
    exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hx (by norm_num))
  have hd : ‖2 / (x : ℂ)‖ ≤ 2 * x ^ ((1 : ℝ)/2) := by
    refine le_trans ?_ hc
    rw [norm_div, Complex.norm_of_nonneg hp.le]
    exact div_le_self (norm_nonneg _) hx
  have hA := quotient_bound ha (product_lower h₀ h₁)
  have hB := quotient_bound hb (product_lower hm₂ hm₁)
  have hC := quotient_bound hc (product_lower h₀ hm₂)
  have hD := quotient_bound hd (product_lower h₁ hm₁)
  unfold pairedKernel
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add hA hB)) hC)) hD).trans_eq ?_)
  ring

end Secondgen.Admission.OddURH.O02Riesz

end
