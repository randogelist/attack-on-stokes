import AHVRPNTChecks.GPExceedance.Spine.Antiderivative
import AHVRPNTChecks.GPExceedance.Spine.Germ

/-! The literal finite prime sum and integral, and the existing four-dimensional moment normalization. -/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace AHVR.PrimeReconstruction.GPExceedance

private theorem prime_log_row (k n : ℕ) :
    (LSeries.logMul^[k] primeCoeff) n = Complex.log (n : ℂ)^k * primeCoeff n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change Complex.log (n : ℂ) * (LSeries.logMul^[k] primeCoeff) n = _
    rw [ih, pow_succ]
    ring

theorem finitePrime_eq_sum (k : ℕ) (t : ℝ) :
    finitePrime k t =
      (∑ p ∈ (Finset.range (10^(k+1)+1)).filter Nat.Prime,
        (Real.log p : ℂ)^(k+1) / (p : ℂ)^(center t)) / (k.factorial : ℂ) := by
  rw [finitePrime, Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro n _
  by_cases hn : n.Prime
  · rw [if_pos hn, primeTerm, LSeries.term_of_ne_zero hn.ne_zero,
      prime_log_row, primeCoeff, if_pos hn, ← Complex.natCast_log, pow_succ]
  · by_cases hz : n = 0
    · simp [primeTerm, hz]
    · simp [primeTerm, LSeries.term_of_ne_zero hz, prime_log_row, primeCoeff, hn]

theorem discrepancy_eq (k : ℕ) (t : ℝ) :
    discrepancy k t =
      ((∑ p ∈ (Finset.range (10^(k+1)+1)).filter Nat.Prime,
        (Real.log p : ℂ)^(k+1) / (p : ℂ)^(center t)) -
       (∫ x : ℝ in (1 : ℝ)..((10 : ℝ)^(k+1)),
        (Real.log x : ℂ)^k / (x : ℂ)^(center t))) / (k.factorial : ℂ) := by
  rw [discrepancy, finitePrime_eq_sum, finitePole_eq_integral, sub_div]

private theorem euler_coeff (t : ℝ) (k : ℕ) :
    coeff regLog (center t) k =
      primePowerMoment (1 : DirichletCharacter ℂ 1) k (center t) / (k.factorial : ℂ)
        - poleTerm k t := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hc : 1 < (center t).re := by norm_num [center]
  have hn : center t ≠ 1 := by intro h; rw [h, Complex.one_re] at hc; exact lt_irrefl _ hc
  have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg : regLog =ᶠ[𝓝 (center t)] fun s => primePowerMoment χ 0 s - 1/(s-1) := by
    filter_upwards [ho.mem_nhds hc] with s hs
    exact regLog_euler hs
  rw [coeff_congr hg k, coeff_sub (GP4D.analyticAt_moment_zero χ hc) (analytic_fraction hn 1),
    coeff_fraction 1 1 k hn, coeff, GP4D.deriv_moment_zero χ k hc, ← mul_assoc, ← mul_pow]
  simp only [neg_mul_neg, one_mul, one_pow, χ, poleTerm]

/-- The factor (k+1)! belongs to the radial Laplacian. The additional k!
comes from Taylor expansion at center t. -/
theorem coeff_regLog_eq_GP4D (t : ℝ) (k : ℕ) :
    coeff regLog (center t) k =
      ((-1 : ℂ)^k *
        (GP4D.laplacian^[k] (GP4D.lift4 (center t)
          (fun z => -deriv riemannZeta z / riemannZeta z))) 0 /
        ((k+1).factorial : ℂ)) / (k.factorial : ℂ) - poleTerm k t := by
  rw [euler_coeff, GP4D.GP_4D_ZETA_MOMENT k
    (show 1 < (center t).re by norm_num [center])]

end AHVR.PrimeReconstruction.GPExceedance
