import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The derivative of the right-end comparison changes sign at π/2. -/

namespace SteklovOdd

/-- The factor 2 cos(2r/3) − 1 gives the exact point where the sign changes. -/
theorem cosine_scale_defect (r : ℝ) :
    (1 - Real.cos r) - (3 * (2 / 3 : ℝ)) * (1 - Real.cos ((2 / 3) * r)) =
      (1 - Real.cos (r / 3)) * (2 * Real.cos ((2 / 3) * r) - 1) := by
  have h₂ : (2 / 3 : ℝ) * r = 2 * (r / 3) := by ring
  have h₃ : Real.cos r = 4 * Real.cos (r / 3) ^ 3 - 3 * Real.cos (r / 3) := by
    simpa only [show 3 * (r / 3) = r by ring] using Real.cos_three_mul (r / 3)
  rw [h₂, h₃, Real.cos_two_mul]
  ring

theorem cosine_scale_right_half {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    (3 * (2 / 3 : ℝ)) * (1 - Real.cos ((2 / 3) * r)) ≤ 1 - Real.cos r := by
  have hc : Real.cos (Real.pi / 3) ≤ Real.cos ((2 / 3) * r) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [hr.1])
      (by linarith only [Real.pi_pos]) (by linarith only [hr.2])
  rw [Real.cos_pi_div_three] at hc
  apply sub_nonneg.mp
  rw [cosine_scale_defect]
  exact mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by linarith only [hc])

theorem cosine_scale_right {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (Real.pi / 3)) :
    (3 * (2 / 3 : ℝ)) * (1 - Real.cos ((2 / 3) * r)) ≤ 1 - Real.cos r :=
  cosine_scale_right_half ⟨hr.1, by linarith only [hr.2, Real.pi_pos]⟩

theorem cosine_scale_right_reverse {r : ℝ}
    (hr : r ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 5)) :
    1 - Real.cos r ≤ (3 * (2 / 3 : ℝ)) * (1 - Real.cos ((2 / 3) * r)) := by
  have hc : Real.cos ((2 / 3) * r) ≤ Real.cos (Real.pi / 3) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [Real.pi_pos])
      (by linarith only [hr.2, Real.pi_pos]) (by linarith only [hr.1])
  rw [Real.cos_pi_div_three] at hc
  apply sub_nonpos.mp
  rw [cosine_scale_defect]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.cos_le_one _))
    (by linarith only [hc])

end SteklovOdd
