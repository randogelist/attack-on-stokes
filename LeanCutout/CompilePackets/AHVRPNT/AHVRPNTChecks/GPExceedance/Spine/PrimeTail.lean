import AHVRPNTChecks.GPExceedance.Spine.Base

/-!
# Removing the prime cutoff at the critical scale

Past 10^(k+1), the scaled kth Taylor monomial is bounded by n^(49/50).
This leaves an absolutely summable log n / n^(51/50) majorant at 2+it.
The majorant is uniform in t. No PNT or zero-free region is used here.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AHVR.PrimeReconstruction.GPExceedance

theorem three_rpow_ten : (3 : ℝ) ≤ (10 : ℝ) ^ (12/25 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (show (25 : ℕ) ≠ 0 by decide)
    (show (0 : ℝ) ≤ (10 : ℝ) ^ (12/25 : ℝ) by positivity)
  rw [← Real.rpow_mul_natCast (show (0 : ℝ) ≤ 10 by norm_num),
    show (12/25 : ℝ) * ((25 : ℕ) : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  norm_num

theorem cutoff_factorial {x : ℝ} {k : ℕ} (hx : 1 ≤ x) (hcut : (10 : ℝ)^k ≤ x) :
    (3 / 2 : ℝ)^k * (Real.log x)^k / (k.factorial : ℝ) ≤ x ^ (49/50 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_nonneg hx
  have h₁ : (3 : ℝ)^k ≤ x ^ (12/25 : ℝ) := by
    calc
      _ ≤ ((10 : ℝ) ^ (12/25 : ℝ))^k :=
        pow_le_pow_left₀ (by norm_num) three_rpow_ten k
      _ = ((10 : ℝ)^k) ^ (12/25 : ℝ) := by
        rw [← Real.rpow_mul_natCast (show (0 : ℝ) ≤ 10 by norm_num), mul_comm (12/25 : ℝ),
          Real.rpow_natCast_mul (show (0 : ℝ) ≤ 10 by norm_num)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hcut (by norm_num)
  have h₂ : (Real.log x * (1/2))^k / (k.factorial : ℝ) ≤ x ^ (1/2 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0]
    exact Real.pow_div_factorial_le_exp (Real.log x * (1/2)) (by positivity) k
  calc
    _ = (3 : ℝ)^k * ((Real.log x * (1/2))^k / (k.factorial : ℝ)) := by
      rw [← mul_div_assoc, ← mul_pow, ← mul_pow,
        show (3/2 : ℝ) * Real.log x = 3 * (Real.log x * (1/2)) by ring]
    _ ≤ x ^ (12/25 : ℝ) * x ^ (1/2 : ℝ) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num

private theorem logMul_prime (k n : ℕ) :
    (LSeries.logMul^[k] primeCoeff) n = Complex.log (n : ℂ)^k * primeCoeff n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change Complex.log (n : ℂ) * (LSeries.logMul^[k] primeCoeff) n = _
    rw [ih, pow_succ]
    ring

private def major (n : ℕ) : ℝ :=
  (3/2 : ℝ) * ‖LSeries.term (LSeries.logMul (1 : ℕ → ℂ)) ((51/50 : ℝ) : ℂ) n‖

private theorem summable_major : Summable major := by
  have h : LSeriesSummable (LSeries.logMul (1 : ℕ → ℂ)) ((51/50 : ℝ) : ℂ) := by
    apply LSeriesSummable_logMul_of_lt_re
    rw [LSeries.abscissaOfAbsConv_one, Complex.ofReal_re]
    exact_mod_cast (show (1 : ℝ) < 51/50 by norm_num)
  exact (summable_norm_iff.mpr h).mul_left (3/2 : ℝ)

private def tailTerm (k : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  if n ≤ 10^(k+1) then 0 else (3/2 : ℂ)^(k+1) * primeTerm k t n

private theorem tailTerm_le (k : ℕ) (t : ℝ) (n : ℕ) : ‖tailTerm k t n‖ ≤ major n := by
  have hmaj : 0 ≤ major n := by unfold major; positivity
  by_cases hn : n ≤ 10^(k+1)
  · simpa only [tailTerm, if_pos hn, norm_zero] using hmaj
  have hlarge : (10 : ℕ)^(k+1) < n := lt_of_not_ge hn
  have hn0 : n ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) hlarge).ne'
  have hn1 : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
  have hn' : 0 < (n : ℝ) := by linarith
  have hcut : (10 : ℝ)^k ≤ n := by
    have h : (10 : ℕ)^k ≤ n :=
      (pow_le_pow_right₀ (by decide : 1 ≤ (10 : ℕ)) (Nat.le_succ k)).trans hlarge.le
    exact_mod_cast h
  have hlog := Real.log_nonneg hn1
  have hlog' : ‖Complex.log (n : ℂ)‖ = Real.log n := by
    rw [← Complex.natCast_log, Complex.norm_real, Real.norm_of_nonneg hlog]
  have hscale : ‖(3/2 : ℂ)‖ = 3/2 := by simp only [norm_div, Complex.norm_ofNat]
  have hc : (center t).re = 2 := by simp [center]
  rw [tailTerm, if_neg hn, norm_mul, norm_pow, hscale, primeTerm, norm_div,
    LSeries.norm_term_eq, if_neg hn0, logMul_prime, norm_mul, norm_pow, hlog', hc]
  by_cases hp : n.Prime
  · rw [major, LSeries.norm_term_eq, if_neg hn0, Complex.ofReal_re,
      LSeries.logMul, Pi.one_apply, mul_one, hlog', primeCoeff, if_pos hp,
      Complex.norm_real, Real.norm_of_nonneg hlog, Complex.norm_natCast]
    calc
      _ = (3/2 : ℝ) * ((3/2 : ℝ)^k * (Real.log n)^k / (k.factorial : ℝ)) *
          (Real.log n / (n : ℝ) ^ (2 : ℝ)) := by rw [pow_succ]; ring
      _ ≤ (3/2 : ℝ) * (n : ℝ) ^ (49/50 : ℝ) * (Real.log n / (n : ℝ) ^ (2 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (cutoff_factorial hn1 hcut) (by norm_num))
          (by positivity)
      _ = _ := by
        have he : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (49/50 : ℝ) * (n : ℝ) ^ (51/50 : ℝ) := by
          rw [← Real.rpow_add hn']; norm_num
        rw [he]
        have h₁ := (Real.rpow_pos_of_pos hn' (49/50 : ℝ)).ne'
        have h₂ := (Real.rpow_pos_of_pos hn' (51/50 : ℝ)).ne'
        field_simp <;> ring
  · simpa only [primeCoeff, if_neg hp, norm_zero, mul_zero, zero_div] using hmaj

private theorem tailTerm_sum (k : ℕ) (t : ℝ) :
    ∑' n, tailTerm k t n = (3/2 : ℂ)^(k+1) * (fullPrime k t - finitePrime k t) := by
  let f : ℕ → ℂ := fun n => if n ≤ 10^(k+1) then primeTerm k t n else 0
  have hf : HasSum f (finitePrime k t) := by
    have h : HasSum f (∑ n ∈ Finset.range (10^(k+1)+1), f n) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      simp only [Finset.mem_range, Nat.lt_succ_iff] at hn
      simp only [f, if_neg hn]
    have he : (∑ n ∈ Finset.range (10^(k+1)+1), f n) = finitePrime k t := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [f, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    rwa [he] at h
  have ht : Summable (tailTerm k t) := summable_major.of_norm_bounded (tailTerm_le k t)
  have hall : HasSum (fun n => (3/2 : ℂ)^(k+1) * primeTerm k t n)
      ((3/2 : ℂ)^(k+1) * finitePrime k t + ∑' n, tailTerm k t n) := by
    apply ((hf.mul_left ((3/2 : ℂ)^(k+1))).add ht.hasSum).congr_fun
    intro n
    by_cases hn : n ≤ 10^(k+1) <;> simp [f, tailTerm, hn]
  have he := hall.tsum_eq
  rw [tsum_mul_left] at he
  rw [fullPrime, mul_sub, he]
  ring

/-- Tannery's theorem at the joint cutoff and moment order. -/
theorem prime_tail (t : ℝ) :
    Tendsto (fun k : ℕ => (3/2 : ℂ)^(k+1) * (finitePrime k t - fullPrime k t))
      atTop (𝓝 0) := by
  have hp (k : ℕ) : k ≤ 10^(k+1) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h : 0 < (10 : ℕ)^(k+1) := by positivity
      rw [pow_succ 10 (k+1)]
      omega
  have hab (n : ℕ) : Tendsto (fun k : ℕ => tailTerm k t n) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    simp [tailTerm, hk.trans (hp k)]
  have ht : Tendsto (fun k : ℕ => ∑' n, tailTerm k t n) atTop (𝓝 (∑' _n : ℕ, (0 : ℂ))) :=
    tendsto_tsum_of_dominated_convergence (f := fun k n => tailTerm k t n)
      (g := fun _ => (0 : ℂ)) summable_major hab
      (Eventually.of_forall fun k => tailTerm_le k t)
  have hneg := ht.neg
  rw [tsum_zero, neg_zero] at hneg
  refine hneg.congr fun k => ?_
  rw [tailTerm_sum]
  ring

end AHVR.PrimeReconstruction.GPExceedance
