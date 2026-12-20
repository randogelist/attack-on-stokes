import FRONTIER_PRIME.AxisUnit.PrimeMoment

/-! One rational prime in the logarithmic derivative of the Euler product. -/

namespace FrontierPrime.AU
set_option autoImplicit false

noncomputable def eulerFactor (m n q : ℕ) (z : ℂ) : ℂ :=
  if q.Prime then
    ((1 - Complex.exp (-(UC.inertiaDegree m n q : ℂ) * (Real.log q : ℂ) * z)) ^
      UC.primesAbove m n q)⁻¹
  else 1

private theorem factor_prime {m n q : ℕ} (hq : q.Prime) :
    eulerFactor m n q = fun z : ℂ =>
      ((1 - Complex.exp (-(UC.inertiaDegree m n q : ℂ) * (Real.log q : ℂ) * z)) ^
        UC.primesAbove m n q)⁻¹ := by
  funext z
  rw [eulerFactor, if_pos hq]

private theorem factor_other {m n q : ℕ} (hq : ¬ q.Prime) :
    eulerFactor m n q = fun _ : ℂ => 1 := by
  funext z
  rw [eulerFactor, if_neg hq]

private theorem factor_base_deriv (a z : ℂ) :
    HasDerivAt (fun w : ℂ => 1 - Complex.exp (a * w))
      (-(Complex.exp (a * z) * a)) z := by
  have h : HasDerivAt (fun w : ℂ => a * w) a z := hasDerivAt_const_mul a
  exact h.cexp.const_sub 1

/-- Local regularity already holds to the right of the imaginary axis. -/
theorem euler_factor_regular {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (q : ℕ)
    {z : ℂ} (hz : 0 < z.re) :
    eulerFactor m n q z ≠ 0 ∧ DifferentiableAt ℂ (eulerFactor m n q) z := by
  by_cases hq : q.Prime
  · rw [factor_prime hq]
    let a := -(UC.inertiaDegree m n q : ℂ) * (Real.log q : ℂ)
    have hf : 0 < (UC.inertiaDegree m n q : ℝ) := by
      exact_mod_cast (UC.local_facts hm hn hq).1
    have hl : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
    have hr : (a * z).re = -((UC.inertiaDegree m n q : ℝ) * Real.log q * z.re) := by
      have hac : a = ((-(UC.inertiaDegree m n q : ℝ) * Real.log q : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast]
      rw [hac, Complex.re_ofReal_mul, neg_mul, neg_mul]
    have he : ‖Complex.exp (a * z)‖ < 1 := by
      rw [Complex.norm_exp, Real.exp_lt_one_iff, hr]
      exact neg_neg_of_pos (mul_pos (mul_pos hf hl) hz)
    have hb : 1 - Complex.exp (a * z) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      rw [← h, norm_one] at he
      exact lt_irrefl _ he
    have hp := pow_ne_zero (UC.primesAbove m n q) hb
    exact ⟨inv_ne_zero hp,
      ((factor_base_deriv a z).differentiableAt.pow (UC.primesAbove m n q)).inv hp⟩
  · rw [factor_other hq]
    exact ⟨one_ne_zero, by fun_prop⟩

private theorem factor_log (a z : ℂ) (g : ℕ) :
    logDeriv (fun w : ℂ => ((1 - Complex.exp (a * w)) ^ g)⁻¹) z =
      (g : ℂ) * a / (Complex.exp (-(a * z)) - 1) := by
  have hd := factor_base_deriv a z
  have hp : logDeriv (fun w : ℂ => ((1 - Complex.exp (a * w)) ^ g)⁻¹) z =
      -(g : ℂ) * logDeriv (fun w : ℂ => 1 - Complex.exp (a * w)) z := by
    simpa only [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast] using
      logDeriv_fun_zpow hd.differentiableAt (-(g : ℤ))
  rw [hp, logDeriv_apply, hd.deriv, Complex.exp_neg]
  rw [← mul_div_mul_right ((g : ℂ) * a) ((Complex.exp (a * z))⁻¹ - 1)
    (Complex.exp_ne_zero (a * z)), sub_mul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
  ring

theorem euler_factor_logDeriv (m n j q : ℕ) :
    logDeriv (eulerFactor m n q) (2 * (j : ℂ)) = ((-UC.eulerTerm m n j q : ℝ) : ℂ) := by
  by_cases hq : q.Prime
  · rw [factor_prime hq, factor_log, UC.eulerTerm, if_pos hq]
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
    have he : -(-(UC.inertiaDegree m n q : ℂ) * (Real.log q : ℂ) * (2 * (j : ℂ))) =
        ((2 * j * UC.inertiaDegree m n q : ℕ) : ℂ) * (Real.log q : ℂ) := by
      push_cast
      ring
    rw [he, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hq0]
    push_cast
    ring
  · rw [factor_other hq, logDeriv_const, UC.eulerTerm, if_neg hq]
    simp

theorem euler_factor_at {m n j : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hj : 1 ≤ j)
    (q : ℕ) :
    eulerFactor m n q (2 * (j : ℂ)) ≠ 0 ∧
      DifferentiableAt ℂ (eulerFactor m n q) (2 * (j : ℂ)) ∧
      (logDeriv (eulerFactor m n q) (2 * (j : ℂ))).re = -UC.eulerTerm m n j q := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j from hj)
  have hz : 0 < (2 * (j : ℂ)).re := by
    rw [show (2 * (j : ℂ)).re = 2 * (j : ℝ) by simp [Complex.mul_re]]
    positivity
  obtain ⟨hne, hd⟩ := euler_factor_regular hm hn q hz
  exact ⟨hne, hd, by rw [euler_factor_logDeriv, Complex.ofReal_re]⟩

end FrontierPrime.AU
