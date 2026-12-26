import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! On a half period, scaling an angle by 11/20 contracts the cosine
defect by a factor small enough to absorb the multiplier 3 · 11/20. -/

namespace SteklovOdd

theorem sin_scale_half {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    Real.sin ((11 / 20) * r) ^ 2 ≤ (2 * (11 / 20 : ℝ) ^ 2) * Real.sin r ^ 2 := by
  have ha : (11 / 20) * r ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith only [hr.1], by linarith only [hr.1, hr.2]⟩
  have hs := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, Real.pi_pos.le⟩ ha
    (show (0 : ℝ) ≤ 1 / 11 by norm_num) (show (0 : ℝ) ≤ 10 / 11 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at hs
  rw [show 10 / 11 * (11 / 20 * r) = r / 2 by ring] at hs
  have hlin : Real.sin ((11 / 20) * r) ≤ (11 / 10) * Real.sin (r / 2) := by
    linarith only [hs]
  have hsq := pow_le_pow_left₀ (Real.sin_nonneg_of_mem_Icc ha) hlin 2
  rw [mul_pow] at hsq
  have hc : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hr.1, hr.2⟩
  have hp := mul_nonneg hc (sub_nonneg.mpr (Real.cos_le_one r))
  have he := Real.cos_two_mul_eq_one_sub (r / 2)
  rw [show 2 * (r / 2) = r by ring] at he
  linarith only [hsq, hp, he, Real.sin_sq_add_cos_sq r]

theorem cosine_scale_half {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) Real.pi) :
    (3 * (11 / 20 : ℝ)) * (1 - Real.cos ((11 / 20) * r)) ≤ 1 - Real.cos r := by
  have hs := sin_scale_half (r := r / 2) ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have ha := Real.cos_two_mul_eq_one_sub (11 / 20 * (r / 2))
  have hb := Real.cos_two_mul_eq_one_sub (r / 2)
  rw [show 2 * (11 / 20 * (r / 2)) = 11 / 20 * r by ring] at ha
  rw [show 2 * (r / 2) = r by ring] at hb
  linarith only [hs, ha, hb, sq_nonneg (Real.sin (r / 2))]

end SteklovOdd
