import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! The first cosine has strictly more than its mean mass on the two
arcs centered at its extrema. -/

namespace SteklovOdd

open MeasureTheory

theorem cosine_centered_mass (a : ℝ) :
    (∫ x in -a..a, Real.cos x ^ 2) = a + Real.sin (2 * a) / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x / 2 + Real.sin (2 * x) / 4)
      (Real.cos t ^ 2) t := by
    have he : (1 : ℝ) / 2 + Real.cos (2 * t) * (2 * 1) / 4 = Real.cos t ^ 2 := by
      rw [Real.cos_two_mul]
      ring
    rw [← he]
    exact ((hasDerivAt_id' t).div_const 2).add
      (((hasDerivAt_id' t).const_mul 2).sin.div_const 4)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((Real.continuous_cos.pow 2).intervalIntegrable _ _), mul_neg, Real.sin_neg]
  ring

theorem cosine_arcs_mass (α : ℝ) :
    2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), Real.cos x ^ 2) =
      Real.pi * α + Real.sin (Real.pi * α) := by
  rw [cosine_centered_mass, show 2 * (Real.pi * α / 2) = Real.pi * α by ring]
  ring

theorem cosine_arcs_value {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    Real.pi * α < 2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), Real.cos x ^ 2) := by
  have h : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  rw [cosine_arcs_mass]
  exact lt_add_of_pos_right _ (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha.1) h)

end SteklovOdd
