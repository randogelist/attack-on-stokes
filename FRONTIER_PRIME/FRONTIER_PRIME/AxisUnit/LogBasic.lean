import FRONTIER_PRIME.AxisUnit.Defs

/-! Logarithmic moments on the unit interval. -/

namespace FrontierPrime.AU
set_option autoImplicit false

theorem log_power_integrable (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => t ^ n * Real.log t) MeasureTheory.volume 0 1 :=
  (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).continuousOn_mul
    (continuous_pow n).continuousOn

/-- Substitute u = t^(n+1) into the integral of log u. Monotonicity
allows the logarithmic singularity at the left endpoint. -/
theorem log_power (n : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..1, t ^ n * Real.log t) = -1 / ((n : ℝ) + 1) ^ 2 := by
  rw [eq_div_iff (by positivity : ((n : ℝ) + 1) ^ 2 ≠ 0),
    ← intervalIntegral.integral_mul_const]
  calc
    _ = ∫ t : ℝ in (0 : ℝ)..1,
        Real.log (t ^ (n + 1)) * (((n : ℝ) + 1) * t ^ n) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [Real.log_pow, Nat.cast_succ]
      ring
    _ = ∫ u : ℝ in (0 : ℝ) ^ (n + 1)..(1 : ℝ) ^ (n + 1), Real.log u := by
      refine intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (a := 0) (b := 1) (f := fun t : ℝ => t ^ (n + 1))
        (f' := fun t : ℝ => ((n : ℝ) + 1) * t ^ n) (g := Real.log)
        (continuous_pow (n + 1)).continuousOn ?_ ?_
      · intro t _
        simpa only [Nat.cast_succ, Nat.add_sub_cancel] using hasDerivAt_pow (n + 1) t
      · intro t ht
        have ht0 : (0 : ℝ) ≤ t := (le_min le_rfl zero_le_one).trans ht.1.le
        positivity
    _ = -1 := by simp [integral_log]

end FrontierPrime.AU
