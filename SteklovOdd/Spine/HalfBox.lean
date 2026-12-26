import Spine.AngularPositive
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Continuity and change of order for the two coordinates on a closed
half disk. Both statements use nonsingular integrands at radius zero. -/

namespace SteklovOdd

open Set MeasureTheory

theorem continuous_half_integral {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun r => ∫ x in (0 : ℝ)..Real.pi, f r x) := by
  have hc := continuous_parametric_integral_of_continuous (μ := volume)
    (s := Icc (0 : ℝ) Real.pi) (f := f) hf isCompact_Icc
  simpa only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc]
    using hc

theorem half_integral_swap {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ r in (0 : ℝ)..1, ∫ x in (0 : ℝ)..Real.pi, f r x) =
      ∫ x in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..1, f r x := by
  apply intervalIntegral_intervalIntegral_swap
  rw [uIoc_of_le zero_le_one, uIoc_of_le Real.pi_pos.le]
  have hi := hf.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi))) (μ := volume)
  exact hi.mono_set fun _ h => ⟨Ioc_subset_Icc_self h.1, Ioc_subset_Icc_self h.2⟩

theorem half_angular_substitution (f : ℝ → ℝ) (a l : ℝ) :
    l * (∫ x in (0 : ℝ)..Real.pi, f (a + l * x)) = ∫ y in a..a + l * Real.pi, f y := by
  simpa only [smul_eq_mul, mul_zero, add_zero] using
    (intervalIntegral.smul_integral_comp_add_mul f l a (a := 0) (b := Real.pi))

theorem half_square_pair {r l n u v w : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l)
    (he : r * l * w = -n * u) :
    n * (2 * u * v) ≤ l * r * (v ^ 2 + w ^ 2) := by
  have hs := mul_nonneg (mul_nonneg hr hl) (sq_nonneg (v + w))
  linarith only [hs, congrArg (fun z => z * v) he]

end SteklovOdd
