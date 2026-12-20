import FRONTIER_PRIME.AxisUnit.Defs

/-! Moments of log(1 − t) on the unit interval. -/

set_option autoImplicit false

namespace FrontierPrime.AU

theorem log_minus_integrable (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => t ^ n * Real.log (1 - t)) MeasureTheory.volume 0 1 := by
  have hl : IntervalIntegrable (fun t : ℝ => Real.log (1 - t)) MeasureTheory.volume 0 1 := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
  exact hl.continuousOn_mul (continuous_pow n).continuousOn

/-- Build primitives of (n+1)tⁿ log(1−t) that vanish at zero. At each step
the logarithm is multiplied by 1−t, so the primitive stays continuous at one. -/
private theorem log_minus_primitive (n : ℕ) :
    ∃ F : ℝ → ℝ, Continuous F ∧ F 0 = 0 ∧ F 1 = -(harmonic (n + 1) : ℝ) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt F (((n : ℝ) + 1) * (x ^ n * Real.log (1 - x))) x := by
  let g : ℝ → ℝ := fun t => (1 - t) * Real.log (1 - t)
  have hg : Continuous g := Real.continuous_mul_log.comp
    (show Continuous (fun t : ℝ => 1 - t) from continuous_const.sub continuous_id)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g]
  have hgd (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt g ((Real.log (1 - x) + 1) * (-1)) x := by
    have h : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    exact (Real.hasDerivAt_mul_log (sub_ne_zero.mpr hx.2.ne')).comp x h
  induction n with
  | zero =>
    refine ⟨fun t => -g t - t, hg.neg.sub continuous_id, ?_, ?_, ?_⟩
    · simp [hg0]
    · rw [harmonic_succ, harmonic_zero]
      norm_num [hg1]
    · intro x hx
      convert! (hgd x hx).neg.sub (hasDerivAt_id x) using 1
      simp only [Nat.cast_zero, pow_zero]
      ring
  | succ n ih =>
    obtain ⟨F, hF, h0, h1, hd⟩ := ih
    refine ⟨fun t => F t - t ^ (n + 1) * g t - t ^ (n + 2) / ((n + 2 : ℕ) : ℝ),
      ?_, ?_, ?_, ?_⟩
    · exact (hF.sub ((continuous_pow (n + 1)).mul hg)).sub
        ((continuous_pow (n + 2)).div_const _)
    · simp [h0, hg0]
    · dsimp only
      rw [h1, hg1, mul_zero, sub_zero, one_pow, harmonic_succ (n + 1),
        Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]
      ring
    · intro x hx
      have hp := (hasDerivAt_pow (n + 2) x).div_const ((n + 2 : ℕ) : ℝ)
      rw [mul_div_cancel_left₀ _ (by positivity : ((n + 2 : ℕ) : ℝ) ≠ 0),
        show n + 2 - 1 = n + 1 by omega] at hp
      have hpow := hasDerivAt_pow (n + 1) x
      rw [Nat.add_sub_cancel] at hpow
      convert! ((hd x hx).sub (hpow.mul (hgd x hx))).sub hp using 1
      simp only [g, Nat.cast_succ, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

theorem log_minus_integral (n : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..1, t ^ n * Real.log (1 - t)) =
      -(harmonic (n + 1) : ℝ) / ((n : ℝ) + 1) := by
  obtain ⟨F, hc, h0, h1, hd⟩ := log_minus_primitive n
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun t : ℝ => ((n : ℝ) + 1) * (t ^ n * Real.log (1 - t)))
    zero_le_one hc.continuousOn hd ((log_minus_integrable n).const_mul ((n : ℝ) + 1))
  rw [intervalIntegral.integral_const_mul, h1, h0, sub_zero] at hi
  rw [eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0), mul_comm]
  exact hi

end FrontierPrime.AU
