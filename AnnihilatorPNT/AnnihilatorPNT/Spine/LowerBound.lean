import AnnihilatorPNT.Spine.Polynomials

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace AnnihilatorPNT

theorem stair_primeWeight (x : ℝ) : stair primeWeight x = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  unfold stair primeWeight
  apply Finset.sum_subset
  · intro n hn
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le n, (Finset.mem_Icc.mp hn).2⟩
  · intro n hn hnot
    exact if_neg (fun hp => hnot (Finset.mem_Icc.mpr ⟨hp.two_le, (Finset.mem_Icc.mp hn).2⟩))

/-- A coarse lower bound, derived from Chebyshev's explicit inequality. -/
theorem prime_lower :
    ∀ᶠ x : ℝ in atTop, Real.log 2 / 2 * x ≤ stair primeWeight x := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show 0 < Real.log 2 / 16 by positivity)
  filter_upwards [eventually_ge_atTop (4 : ℝ), he] with x hx h
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hl := Real.log_nonneg hx₁
  have hs : 1 ≤ Real.sqrt x := by
    simpa using Real.sqrt_le_sqrt hx₁
  change ‖Real.log x‖ ≤ Real.log 2 / 16 * ‖x ^ (1 / 2 : ℝ)‖ at h
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl,
    abs_of_nonneg (Real.sqrt_nonneg x)] at h
  have h₁ : Real.log (x + 2) ≤ 2 * Real.log x := by
    have hh := Real.log_le_log (by linarith : 0 < x + 2)
      (show x + 2 ≤ x ^ 2 by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx₀.le])
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  have h₂ : Real.log x ≤ Real.sqrt x * Real.log x := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hl
  have h₃ : Real.sqrt x * Real.log x ≤ Real.log 2 / 16 * x := by
    calc
      _ ≤ Real.sqrt x * (Real.log 2 / 16 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x)
      _ = Real.log 2 / 16 * x := by
        rw [← mul_assoc, mul_comm (Real.sqrt x), mul_assoc, Real.mul_self_sqrt hx₀.le]
  rw [stair_primeWeight]
  refine le_trans ?_ (Chebyshev.theta_ge' hx₁)
  linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_left hx hL.le]

theorem selected_lower {s : Family} (hs : Thin s) :
    ∀ᶠ x : ℝ in atTop, Real.log 2 / 4 * x ≤ stair (weight s) x := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : ∀ᶠ x : ℝ in atTop, stair (removed s) x / x < Real.log 2 / 4 :=
    Filter.Tendsto.eventually hs (gt_mem_nhds (by positivity : 0 < Real.log 2 / 4))
  filter_upwards [prime_lower, hr, eventually_gt_atTop (0 : ℝ)] with x hp he hx
  have h := (div_lt_iff₀ hx).mp he
  have hd : stair (removed s) x = stair primeWeight x - stair (weight s) x := by
    simp only [stair, removed, Finset.sum_sub_distrib]
  rw [hd] at h
  linarith only [h, hp]

/-- At phase zero the summands are eventually positive with a fixed margin. -/
theorem zero_phase_lower {s : Family} {Z : ℕ → ℝ} (hs : Thin s) (hz : Phase Z 0) :
    ∀ᶠ x : ℝ in atTop, Real.log 2 / 96 * x ≤ W s Z x := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let e (n : ℕ) := bernoulli ((n : ℝ) * Z n) - 1 / 6
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hz (1 / 12) (by norm_num))
  have he (n : ℕ) (hn : N ≤ n) : |e n| < 1 / 12 := by
    have hb := bernoulli_lipschitz ((n : ℝ) * Z n) 0
    rw [bernoulli_zero, sub_zero] at hb
    refine hb.trans_lt ?_
    simpa only [Real.dist_eq, sub_zero] using hN n hn
  have hw (n : ℕ) : 0 ≤ weight s n := by
    cases s with
    | primes => exact primeWeight_nonneg n
    | roots => by_cases h : IsPrimeRoot n <;> simp [weight, h, primeWeight_nonneg]
  let C := ∑ n ∈ Finset.Icc 2 N, |weight s n * e n|
  filter_upwards [selected_lower hs, eventually_ge_atTop (C / (Real.log 2 / 96))]
    with x hmass hC
  have htail := stair_prefix_tail hw (by norm_num : (0 : ℝ) ≤ 1 / 12) he x
  have hd : stair (fun n => weight s n * e n) x = W s Z x - stair (weight s) x * (1 / 6) := by
    simp only [stair, W, e, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hd] at htail
  have hlow := (abs_le.mp htail).1
  change -(C + stair (weight s) x * (1 / 12)) ≤ _ at hlow
  have hsmall := (div_le_iff₀ (by positivity : 0 < Real.log 2 / 96)).mp hC
  linarith only [hsmall, hmass, hlow]

/-- The boundary integral of a staircase with eventual slope bounded below
by c > 0 is eventually at least c. This does not assume a limiting slope. -/
theorem cutoff_lower {F : ℝ → ℝ} (hint : ∀ a b, IntervalIntegrable (density F) volume a b)
    {c : ℝ} (hc : 0 < c) (hl : ∀ᶠ x : ℝ in atTop, c * x ≤ F x) :
    ∀ᶠ Y : ℝ in atTop, c ≤ cutoff F Y := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hl
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℝ)] with Y hY hy
  have hb : (∫ _t in Y..(2 * Y), c / (2 * Y)) ≤ ∫ t in Y..(2 * Y), density F t := by
    refine intervalIntegral.integral_mono_on (by linarith : Y ≤ 2 * Y)
      intervalIntegrable_const (hint Y (2 * Y)) ?_
    intro t ht
    have ht₀ := hy.trans_le ht.1
    calc
      c / (2 * Y) ≤ c / t := div_le_div_of_nonneg_left hc.le ht₀ ht.2
      _ = c * t / t ^ 2 := by field_simp
      _ ≤ density F t := div_le_div_of_nonneg_right (hN t (hY.trans ht.1)) (sq_nonneg t)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  rw [dyadic_boundary F hint]
  calc
    c = 2 * ((2 * Y - Y) * (c / (2 * Y))) := by
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)

/-- A zero relation contradicts vanishing by Chebyshev's bound alone on all
primes, or with the excluded-mass estimate on the prime roots. -/
theorem zero_phase_not_vanishing {s : Family} {Z : ℕ → ℝ} (hs : Thin s) (hz : Phase Z 0) :
    ¬ Response s Z 0 := by
  intro h
  have hc : 0 < Real.log 2 / 96 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hlo := cutoff_lower (F := W s Z) (stair_integrable _) hc (zero_phase_lower hs hz)
  have hhi : ∀ᶠ Y in atTop, cutoff (W s Z) Y < Real.log 2 / 96 :=
    Filter.Tendsto.eventually h (gt_mem_nhds hc)
  obtain ⟨_, hl, hh⟩ := (hlo.and hhi).exists
  exact (not_lt_of_ge hl) hh

theorem vanishing_implies_independence {s : Family} (hs : Thin s) (h : AllVanish s) :
    AlgebraicIndependent ℚ oddZeta := by
  apply algebraicIndependent_iff.mpr
  intro P hz
  by_contra hn
  have hp := nonconstant_of_relation hn hz
  have hr := harmonic_polynomial_rate P
  have hzero : zetaValue P = 0 := hz
  rw [hzero] at hr
  exact zero_phase_not_vanishing hs hr (h P hp)

end AnnihilatorPNT

end
