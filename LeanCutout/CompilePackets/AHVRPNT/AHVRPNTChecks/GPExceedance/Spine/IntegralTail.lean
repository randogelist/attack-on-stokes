import AHVRPNTChecks.GPExceedance.Spine.Base

/-!
The centered integral contributes the complete pole term minus a finite
exponential polynomial. At X = 10^(k+1), the latter has scaled norm at
most (3 / √10)^(k+1), uniformly over all real heights.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace AHVR.PrimeReconstruction.GPExceedance

private theorem pole_poly_bound (k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖∑ j ∈ Finset.range (k+1), (u : ℂ)^j / (j.factorial : ℂ) / z^(k+1-j)‖ ≤
      (2 : ℝ)^(k+1) * Real.exp (u/2) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (show 0 ≤ u/2 by positivity) (k+1))
    (show (0 : ℝ) ≤ 2^(k+1) by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_div, norm_div, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hu, Complex.norm_natCast]
  calc
    _ ≤ u^j / (j.factorial : ℝ) := div_le_self (by positivity) (one_le_pow₀ hz)
    _ = (2 : ℝ)^j * ((u/2)^j / (j.factorial : ℝ)) := by
      rw [← mul_div_assoc, ← mul_pow, show 2 * (u/2) = u by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_range.mp hj).le)
      (by positivity)

private theorem pole_rate_lt : 3 * Real.exp (-(Real.log 10 / 2)) < 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  have hs : Real.exp (Real.log 10 / 2) ^ 2 = 10 := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by norm_num)]
  nlinarith only [hs, Real.exp_pos (Real.log 10 / 2)]

private theorem pole_factor (n : ℕ) :
    (3/2 : ℝ)^n * (Real.exp (-Real.log ((10 : ℝ)^n)) *
      (2^n * Real.exp (Real.log ((10 : ℝ)^n) / 2))) =
    (3 * Real.exp (-(Real.log 10 / 2)))^n := by
  let u := Real.log ((10 : ℝ)^n)
  have he : Real.exp (-u) * Real.exp (u/2) = Real.exp (-(Real.log 10 / 2))^n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    unfold u
    rw [Real.log_pow]
    congr 1
    ring
  calc
    _ = ((3/2 : ℝ)*2)^n * (Real.exp (-u) * Real.exp (u/2)) := by
      unfold u
      rw [mul_pow]
      ring
    _ = _ := by rw [he, ← mul_pow, show (3/2 : ℝ)*2 = 3 by norm_num]

theorem integral_tail_bound (k : ℕ) (t : ℝ) :
    ‖(3/2 : ℂ)^(k+1) * (finitePole k t - poleTerm k t)‖ ≤
      (3 * Real.exp (-(Real.log 10 / 2)))^(k+1) := by
  have hz : 1 ≤ ‖center t - 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm (center t - 1))
    norm_num [center]
  have he (v : ℝ) : ((1 - center t) * (v : ℂ)).re = -v := by
    simp [center] <;> ring
  have hu : 0 ≤ Real.log ((10 : ℝ)^(k+1)) :=
    Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hs : ‖(3/2 : ℂ)‖ = 3/2 := by norm_num [norm_div]
  rw [finitePole, sub_right_comm, sub_self, zero_sub, norm_mul, norm_neg, norm_mul,
    norm_pow, hs, Complex.norm_exp, he, ← pole_factor]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pole_poly_bound k hu hz) (Real.exp_pos _).le) (by positivity)

theorem integral_tail (t : ℝ) :
    Tendsto (fun k : ℕ => (3/2 : ℂ)^(k+1) * (finitePole k t - poleTerm k t))
      atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 3 * Real.exp (-(Real.log 10 / 2)) by positivity) pole_rate_lt
  exact squeeze_zero_norm (fun k => integral_tail_bound k t)
    (h.comp (tendsto_add_atTop_nat 1))

end AHVR.PrimeReconstruction.GPExceedance
