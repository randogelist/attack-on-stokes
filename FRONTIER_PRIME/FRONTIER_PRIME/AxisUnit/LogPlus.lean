import FRONTIER_PRIME.AxisUnit.Defs

/-! Moments of log(1 + t) from the recurrence for the integrals of tⁿ/(1 + t). -/

noncomputable section
namespace FrontierPrime.AU
set_option autoImplicit false

private theorem plus_ne (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : 1 + t ≠ 0 := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact (add_pos_of_pos_of_nonneg zero_lt_one ht.1).ne'

private theorem plus_inv_cont :
    ContinuousOn (fun t : ℝ => (1 + t)⁻¹) (Set.uIcc (0 : ℝ) 1) := by
  have h : Continuous (fun t : ℝ => 1 + t) := by fun_prop
  exact h.continuousOn.inv₀ plus_ne

private theorem plus_log_deriv (x : ℝ) (hx : x ∈ Set.uIcc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + x)⁻¹) x := by
  simpa only [one_div] using ((hasDerivAt_id' x).const_add (1 : ℝ)).log (plus_ne x hx)

theorem log_plus_integrable (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => t ^ n * Real.log (1 + t)) MeasureTheory.volume 0 1 := by
  have hc : ContinuousOn (fun t : ℝ => Real.log (1 + t)) (Set.uIcc (0 : ℝ) 1) :=
    fun x hx => (plus_log_deriv x hx).continuousAt.continuousWithinAt
  exact ((continuous_pow n).continuousOn.mul hc).intervalIntegrable

private def plusR (n : ℕ) : ℝ := ∫ t : ℝ in (0 : ℝ)..1, t ^ n * (1 + t)⁻¹

private theorem plusR_int (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => t ^ n * (1 + t)⁻¹) MeasureTheory.volume 0 1 :=
  ((continuous_pow n).continuousOn.mul plus_inv_cont).intervalIntegrable

private theorem plusR_zero : plusR 0 = Real.log 2 := by
  unfold plusR
  simp only [pow_zero, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => Real.log (1 + t)) (f' := fun t : ℝ => (1 + t)⁻¹)
    plus_log_deriv plus_inv_cont.intervalIntegrable]
  rw [add_zero, Real.log_one, sub_zero, show (1 : ℝ) + 1 = 2 by norm_num]

private theorem plusR_succ (n : ℕ) :
    plusR (n + 1) = ((n + 1 : ℕ) : ℝ)⁻¹ - plusR n := by
  apply eq_sub_iff_add_eq.mpr
  unfold plusR
  rw [← intervalIntegral.integral_add (plusR_int (n + 1)) (plusR_int n)]
  calc
    _ = ∫ t : ℝ in (0 : ℝ)..1, t ^ n := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [pow_succ, ← add_mul, show t ^ n * t + t ^ n = t ^ n * (1 + t) by ring,
        mul_assoc, mul_inv_cancel₀ (plus_ne t ht), mul_one]
    _ = _ := by
      rw [integral_pow n, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, one_div,
        Nat.cast_add, Nat.cast_one]

private theorem harmonic_add_one (n : ℕ) :
    (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹ := by
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]

private theorem plusR_even (j : ℕ) :
    plusR (2 * j) = Real.log 2 - (harmonic (2 * j) : ℝ) + (harmonic j : ℝ) := by
  induction j with
  | zero => simp [plusR_zero]
  | succ j ih =>
    have he : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    have half : ((2 * j + 1 + 1 : ℕ) : ℝ)⁻¹ = ((j + 1 : ℕ) : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by
      rw [← he, Nat.cast_mul, Nat.cast_two, mul_inv_rev]
    rw [he, plusR_succ (2 * j + 1), plusR_succ (2 * j), ih,
      harmonic_add_one (2 * j + 1), harmonic_add_one (2 * j), harmonic_add_one j, half]
    ring

private theorem plusR_odd (j : ℕ) :
    plusR (2 * j + 1) = (harmonic (2 * j + 1) : ℝ) - (harmonic j : ℝ) - Real.log 2 := by
  rw [plusR_succ, plusR_even, harmonic_add_one (2 * j)]
  ring

private theorem log_plus_aux (p : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..1, t ^ p * Real.log (1 + t)) =
      (Real.log 2 - plusR (p + 1)) / ((p : ℝ) + 1) := by
  have hp (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => t ^ (p + 1)) (((p : ℝ) + 1) * x ^ p) x := by
    simpa using hasDerivAt_pow (p + 1) x
  have hc : Continuous (fun t : ℝ => ((p : ℝ) + 1) * t ^ p) := by fun_prop
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ => t ^ (p + 1)) (u' := fun t : ℝ => ((p : ℝ) + 1) * t ^ p)
    (v := fun t : ℝ => Real.log (1 + t)) (v' := fun t : ℝ => (1 + t)⁻¹)
    hp plus_log_deriv (hc.intervalIntegrable 0 1) plus_inv_cont.intervalIntegrable
  simp only [one_pow, one_mul, show (1 : ℝ) + 1 = 2 by norm_num,
    zero_pow (Nat.succ_ne_zero p), zero_mul, sub_zero, mul_assoc] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  rw [eq_div_iff (by positivity : (p : ℝ) + 1 ≠ 0), mul_comm]
  unfold plusR
  linarith only [hi]

theorem log_plus_integral (j : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..1, t ^ (2 * j) * Real.log (1 + t)) =
      (2 * Real.log 2 - (harmonic (2 * j + 1) : ℝ) + (harmonic j : ℝ)) /
        ((2 : ℝ) * j + 1) := by
  rw [log_plus_aux, plusR_odd, Nat.cast_mul, Nat.cast_two]
  ring

theorem log_plus_odd {j : ℕ} (hj : 1 ≤ j) :
    (∫ t : ℝ in (0 : ℝ)..1, t ^ (2 * j - 1) * Real.log (1 + t)) =
      ((harmonic (2 * j) : ℝ) - (harmonic j : ℝ)) / ((2 : ℝ) * j) := by
  have h : 1 ≤ 2 * j := by omega
  rw [log_plus_aux, Nat.sub_add_cancel h, plusR_even, Nat.cast_sub h,
    Nat.cast_mul, Nat.cast_two, Nat.cast_one, sub_add_cancel]
  ring

end FrontierPrime.AU
end
