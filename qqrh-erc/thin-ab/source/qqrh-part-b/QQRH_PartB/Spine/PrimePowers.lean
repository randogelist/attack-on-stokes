import Mathlib.Analysis.Complex.ExponentialBounds
import QQRH_PartB.Spine.GaussianAbel

namespace QQRHPrimeRootArithmetic.PartB
open Chebyshev Real

private theorem logFour : Real.log 4 ≤ 3 / 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9]

private theorem psi_small_power {x : ℝ} (hx : 1 ≤ x) {a : ℝ} (ha : a ≤ 3 / 8) :
    psi (x ^ a) ≤ 6 * x ^ ((3 : ℝ) / 8) := by
  have hx0 : 0 < x := by linarith
  calc
    _ ≤ (Real.log 4 + 4) * x ^ a := psi_le_const_mul_self (by positivity)
    _ ≤ 6 * x ^ a := mul_le_mul_of_nonneg_right (by linarith [logFour]) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ha) (by norm_num)

private theorem psi_sqrt_aux {x : ℝ} (hx : 1 ≤ x) :
    psi (x ^ (2 : ℝ)⁻¹) ≤ 3 / 2 * √x + 8 * x ^ ((3 : ℝ) / 8) := by
  have hx0 : 0 < x := by linarith
  have hs : 1 ≤ √x := by simpa using Real.sqrt_le_sqrt hx
  have hp : 0 < √x := by positivity
  have hl := Real.log_le_rpow_div (ε := 1 / 4) hp.le (by norm_num)
  have he : √(√x) * (√x) ^ ((1 : ℝ) / 4) = x ^ ((3 : ℝ) / 8) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    congr 1 <;> norm_num
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]
  refine (psi_le hs).trans (add_le_add (mul_le_mul_of_nonneg_right logFour hp.le) ?_)
  have hu := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * √(√x))
  linarith only [hu, he]

theorem psi_theta_cutoff {x : ℝ} (hx : (40 : ℝ) ^ 8 ≤ x) :
    psi x - theta x ≤ 2 * √x := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hroot : 40 ≤ x ^ ((1 : ℝ) / 8) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 40 ^ 8) hx
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 40),
      show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h
    exact h
  have htail : 40 * x ^ ((3 : ℝ) / 8) ≤ √x := by
    refine (mul_le_mul_of_nonneg_right hroot (by positivity : 0 ≤ x ^ ((3 : ℝ) / 8))).trans ?_
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]
    norm_num
  have h3 := psi_small_power hx1 (a := (3 : ℝ)⁻¹) (by norm_num)
  have h5 := psi_small_power hx1 (a := (5 : ℝ)⁻¹) (by norm_num)
  linarith only [psi_sub_theta_le_psi_add_psi_add_psi x, psi_sqrt_aux hx1, h3, h5, htail]

theorem source_envelope :
    ∃ A S : ℝ, 0 < A ∧ ∀ (T : ℝ) (hT : 2 ≤ T), (40 : ℝ) ^ 8 ≤ T →
    ∀ x : ℝ, T ≤ x →
      |theta x - x + boxSum hT x| ≤
        A * (x * Real.log (x*T) ^ 2 / T + Real.log x + S) + 2 * √x := by
  obtain ⟨A,S,hA,h⟩ := theta_envelope
  exact ⟨A,S,hA,fun T hT hc x hx =>
    (h T hT x hx).trans (add_le_add le_rfl (psi_theta_cutoff (hc.trans hx)))⟩

end QQRHPrimeRootArithmetic.PartB
