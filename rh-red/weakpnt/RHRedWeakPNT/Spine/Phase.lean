import Mathlib

/-! The oscillatory factor on the vertical line in the truncated Perron formula. -/

namespace RHRedWeakPNT

noncomputable def line (x t : ℝ) : ℂ :=
  ((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I

noncomputable def phase (x t : ℝ) : ℂ := (x : ℂ) ^ line x t

noncomputable def freq (x : ℝ) : ℂ := (Real.log x : ℂ) * Complex.I

theorem phase_deriv {x : ℝ} (hx : 1 < x) (t : ℝ) :
    HasDerivAt (phase x) (freq x * phase x t) t := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  let c : ℂ := ((1 + 1 / Real.log x : ℝ) : ℂ)
  have hline : HasDerivAt (fun z : ℂ => c + z * Complex.I) Complex.I (t : ℂ) := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (t : ℂ)).mul_const Complex.I).const_add c)
  have h : HasDerivAt (phase x) (phase x t * Complex.log (x : ℂ) * Complex.I) t :=
    (hline.const_cpow (c := (x : ℂ)) (Or.inl hxc)).comp_ofReal
  apply h.congr_deriv
  rw [freq, Complex.ofReal_log hx0.le]
  ring

theorem phase_norm {x : ℝ} (hx : 1 < x) (t : ℝ) :
    ‖phase x t‖ = Real.exp 1 * x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hre : (line x t).re = 1 + 1 / Real.log x := by
    rw [line, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
  have hlog : Real.log x * (1 + 1 / Real.log x) = 1 + Real.log x := by
    rw [mul_add, mul_one, one_div, mul_inv_cancel₀ (Real.log_pos hx).ne', add_comm]
  rw [phase, Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre, Real.rpow_def_of_pos hx0,
    hlog, Real.exp_add, Real.exp_log hx0]

theorem freq_norm {x : ℝ} (hx : 1 < x) : ‖freq x‖ = Real.log x := by
  rw [freq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.log_pos hx)]

end RHRedWeakPNT
