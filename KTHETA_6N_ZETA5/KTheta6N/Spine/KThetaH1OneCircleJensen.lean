import KTheta6N.Spine.EnergyBlockExpansion

/-!
Internal candidate only. Uses no new imports beyond frozen sources.
Tests whether the user's Mathlib environment exposes the circle-average log
identity already. No Lean execution or axiom audit has occurred here.
The derived lower bound explicitly excludes c=a: Real.log 0 = 0, so a
naive version without this hypothesis is false when rho < 1.
-/

open MeasureTheory intervalIntegral
namespace KTheta.H1OneCircleJensen
noncomputable section

/-- Exact normalized integral: this depends on Mathlib's circle-average
formula. Its availability in the user's cached Mathlib is not established. -/
theorem normalized_circle_log (c a : ℂ) (rho : ℝ) (hrho : 0 < rho) :
    (2*Real.pi)⁻¹ *
      (∫ theta in (0:ℝ)..2*Real.pi,
        Real.log ‖c + (rho:ℂ) * Complex.exp ((theta:ℂ)*Complex.I) - a‖) =
      Real.log rho + Real.posLog (rho⁻¹ * ‖c-a‖) := by
  have h := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog
    (a := a) (c := c) (R := rho) (ne_of_gt hrho)
  rw [Real.circleAverage_def] at h
  simpa only [circleMap, smul_eq_mul] using h

/-- Diagonal case c=a, handled exactly rather than by log monotonicity. -/
theorem normalized_circle_log_centre (c : ℂ) (rho : ℝ) (hrho : 0 < rho) :
    (2*Real.pi)⁻¹ *
      (∫ theta in (0:ℝ)..2*Real.pi,
        Real.log ‖c + (rho:ℂ) * Complex.exp ((theta:ℂ)*Complex.I) - c‖) =
      Real.log rho := by
  simpa only [sub_self, norm_zero, mul_zero, Real.posLog_zero, add_zero] using
    normalized_circle_log c c rho hrho

/-- Off-centre Jensen lower bound, with the required nonzero distance. -/
theorem normalized_circle_log_ge (c a : ℂ) (rho : ℝ) (hrho : 0 < rho)
    (hne : c ≠ a) :
    Real.log ‖c-a‖ ≤
      (2*Real.pi)⁻¹ *
        (∫ theta in (0:ℝ)..2*Real.pi,
          Real.log ‖c + (rho:ℂ) * Complex.exp ((theta:ℂ)*Complex.I) - a‖) := by
  have hd : ‖c-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hl : Real.log (rho⁻¹ * ‖c-a‖) ≤ Real.posLog (rho⁻¹ * ‖c-a‖) := by
    rw [Real.posLog_apply]
    exact le_max_right _ _
  have hsplit : Real.log (rho⁻¹ * ‖c-a‖) = -Real.log rho + Real.log ‖c-a‖ := by
    rw [Real.log_mul (inv_ne_zero (ne_of_gt hrho)) hd, Real.log_inv]
  rw [normalized_circle_log c a rho hrho]
  rw [hsplit] at hl
  linarith

end
end KTheta.H1OneCircleJensen
