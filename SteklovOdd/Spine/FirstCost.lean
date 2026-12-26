import Spine.FirstMargin
import Spine.SeriesScreen

/-! The exact threshold cost of the first cosine, including both signs
of its coefficient and the zero coefficient. -/

namespace SteklovOdd

private theorem first_cosine_integral (t : ℝ) :
    2 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), Real.cos x ^ 2) =
      cosineFraction t * (Real.pi / 2) := by
  let a := Real.pi * t / 2
  have hc := Real.continuous_cos.pow 2
  have he : (∫ x in -a..0, Real.cos x ^ 2) = ∫ x in (0 : ℝ)..a, Real.cos x ^ 2 := by
    have h := intervalIntegral.integral_comp_neg (fun x => Real.cos x ^ 2) (a := 0) (b := a)
    simpa only [Real.cos_neg, neg_zero] using h.symm
  have h := cosine_arcs_mass t
  change 2 * (∫ x in -a..a, Real.cos x ^ 2) = _ at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (f := fun x => Real.cos x ^ 2)
    (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _), he] at h
  have hs : cosineFraction t * Real.pi = Real.pi * t + Real.sin (Real.pi * t) :=
    first_scaled t
  change 2 * (∫ x in (0 : ℝ)..a, Real.cos x ^ 2) = _
  linarith only [h, hs]

theorem first_excess_exact (v : ℕ → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    excessCost (halfSeries v 1) t 0 ((v 0 * Real.cos (Real.pi * t / 2)) ^ 2) =
      cosineFraction t * halfCost v 1 := by
  have hw : halfSeries v 1 = pairWave (v 0) 0 := by
    funext x
    simp [halfSeries, pairWave]
  have hc : halfCost v 1 = Real.pi / 2 * (v 0) ^ 2 := by simp [halfCost]
  have hab : 4 * |(0 : ℝ)| ≤ |v 0| := by simpa using abs_nonneg (v 0)
  have he : excessCost (halfSeries v 1) t 0 ((v 0 * Real.cos (Real.pi * t / 2)) ^ 2) =
      2 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), (v 0 * Real.cos x) ^ 2) := by
    rw [hw]
    simpa only [pairShift, pairLevel, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero] using pairWave_excess (a := v 0) (b := 0) ht hab
  rw [he, hc]
  simp only [mul_pow]
  rw [intervalIntegral.integral_const_mul, mul_left_comm (2 : ℝ), first_cosine_integral t]
  ring

end SteklovOdd
