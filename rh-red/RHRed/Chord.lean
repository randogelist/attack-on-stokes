import Mathlib

namespace RHRed
open Real

/-- Two secant slopes suffice for the chord used in the Fourier bound. -/
theorem chord {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : x ≤ sin (π / 2 * x) := by
  obtain rfl | hx := hx.eq_or_lt
  · simp
  obtain rfl | hx' := hx'.eq_or_lt
  · simp
  have p := mul_pos pi_div_two_pos hx
  have q : π / 2 * x < π / 2 := mul_lt_of_lt_one_right pi_div_two_pos hx'
  obtain ⟨u, hu, eu⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos p
    Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
  obtain ⟨v, hv, ev⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos q
    Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
  have R := Real.cos_le_cos_of_nonneg_of_le_pi hu.1.le
    (hv.2.le.trans (half_le_self Real.pi_pos.le)) (hu.2.trans hv.1).le
  rw [eu, ev, Real.sin_zero, Real.sin_pi_div_two, sub_zero, sub_zero,
    div_le_div_iff₀ (sub_pos.mpr q) p] at R
  apply le_of_mul_le_mul_left _ pi_div_two_pos
  linarith only [R]

end RHRed
