import AHVRPNTChecks.GPExceedance.Spine.Coefficients
import AHVRPNTChecks.GPExceedance.Spine.Higher
import AHVRPNTChecks.GPExceedance.Spine.Poles
import AHVRPNTChecks.GPExceedance.Spine.IntegralTail
import AHVRPNTChecks.GPExceedance.Spine.PrimeTail

/-! Identify the centered finite prime transform with the signed coefficients of regLog, up to a negligible scaled error. -/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace AHVR.PrimeReconstruction.GPExceedance

private theorem prime_abscissa (t : ℝ) :
    LSeries.abscissaOfAbsConv primeCoeff < (center t).re := by
  have h : LSeries.abscissaOfAbsConv primeCoeff ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun y hy => prime_summable (s := (y : ℂ)) hy)
  exact h.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num [center]))

theorem coeff_prime (t : ℝ) (k : ℕ) :
    coeff (LSeries primeCoeff) (center t) k = fullPrime k t := by
  rw [coeff, LSeries_iteratedDeriv k (prime_abscissa t), ← mul_assoc, ← mul_pow]
  simp only [neg_mul_neg, one_mul, one_pow, fullPrime, primeTerm, LSeries, tsum_div_const]

private theorem coeff_centered (t : ℝ) (k : ℕ) :
    coeff (fun s => LSeries primeCoeff s - 1/(s-1)) (center t) k =
      fullPrime k t - poleTerm k t := by
  have hc : center t ≠ 1 := by
    intro he
    have h := congrArg Complex.re he
    norm_num [center] at h
  have hl := LSeries_analyticOnNhd primeCoeff (center t) (prime_abscissa t)
  rw [coeff_sub hl (analytic_fraction hc 1), coeff_prime, coeff_fraction 1 1 k hc, poleTerm]

/-- At height t ≠ 0 the disk of radius 3/2 misses the pole at 1/2.
At its left edge the no-zeros theorem on Re s = 1 controls the doubled argument. -/
private theorem correction_disk {t : ℝ} (ht : t ≠ 0) :
    ∃ B : ℂ → ℂ, (∀ s : ℂ, ‖center t - s‖ ≤ 3/2 → AnalyticAt ℂ B s) ∧
      (fun s => LSeries primeCoeff s - 1/(s-1)) =ᶠ[𝓝 (center t)]
        (fun s => regLog s - B s) := by
  obtain ⟨f, hf, he⟩ := higher_powers
  let B : ℂ → ℂ := fun s => regLog (2*s) + 1/(2*s-1) + f s
  refine ⟨B, ?_, ?_⟩
  · intro s hs
    have hhalf : 1/2 ≤ s.re := by
      have hh := (Complex.re_le_norm (center t-s)).trans hs
      rw [Complex.sub_re, show (center t).re = 2 by simp [center]] at hh
      linarith
    have h2 : 1 ≤ (2*s).re := by rw [two_mul, Complex.add_re]; linarith
    have hn : 2*s ≠ 1 := by
      intro heq
      have hv : s = 1/2 := by linear_combination heq / 2
      have hh : ‖center t-s‖ ^ 2 = (2 - s.re)^2 + (t - s.im)^2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [center, sq]
      have hle := pow_le_pow_left₀ (norm_nonneg _) hs 2
      rw [hh, hv, show (1/2 : ℂ).re = 1/2 by norm_num,
        show (1/2 : ℂ).im = 0 by norm_num] at hle
      nlinarith only [hle, sq_pos_of_ne_zero ht]
    have hz : 2*s ∉ riemannZetaZeros := fun h =>
      riemannZeta_ne_zero_of_one_le_re h2 (mem_riemannZetaZeros.mp h)
    have hmul : AnalyticAt ℂ (fun u : ℂ => 2*u) s :=
      (show AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) s from analyticAt_const).mul analyticAt_id
    have ha : AnalyticAt ℂ (fun u => regLog u + 1/(u-1)) (2*s) :=
      (regLog_regular hz).add (analytic_fraction hn 1)
    exact (ha.comp hmul).add (hf s (by linarith))
  · have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hc : center t ∈ {s : ℂ | 1 < s.re} := by
      change 1 < (center t).re
      norm_num [center]
    filter_upwards [ho.mem_nhds hc] with s hs
    change 1 < s.re at hs
    have h2 : 1 < (2*s).re := by rw [two_mul, Complex.add_re]; linarith
    dsimp only [B]
    rw [he s hs, regLog_euler hs, regLog_euler h2]
    ring

theorem norm_scale : ‖(3/2 : ℂ)‖ = 3/2 := by norm_num [norm_div]

/-- At each fixed nonzero height, all prime-power corrections disappear on
the critical scale. The statement allows an arbitrary smaller complex scale. -/
theorem finite_to_regLog {t : ℝ} (ht : t ≠ 0) {u : ℂ} (hu : ‖u‖ ≤ 3/2) :
    Tendsto (fun k : ℕ => u^(k+1) *
      (discrepancy k t - coeff regLog (center t) k)) atTop (𝓝 0) := by
  obtain ⟨B,hB,he⟩ := correction_disk ht
  have hc : center t ∉ riemannZetaZeros :=
    fun h => riemannZeta_ne_zero_of_one_le_re
      (show 1 ≤ (center t).re by norm_num [center]) (mem_riemannZetaZeros.mp h)
  have hcB := hB (center t) (by rw [sub_self, norm_zero]; norm_num)
  have hcoe (k : ℕ) : fullPrime k t - poleTerm k t =
      coeff regLog (center t) k - coeff B (center t) k := by
    rw [← coeff_centered t k, coeff_congr he k, coeff_sub (regLog_regular hc) hcB]
  have htail := (prime_tail t).sub (integral_tail t)
  rw [sub_zero] at htail
  have hsmall : Tendsto (fun k : ℕ => u^(k+1) *
      ((finitePrime k t - fullPrime k t) - (finitePole k t - poleTerm k t))) atTop (𝓝 0) := by
    have hn := htail.norm
    rw [norm_zero] at hn
    refine squeeze_zero_norm (fun k => ?_) hn
    rw [← mul_sub, norm_mul, norm_mul, norm_pow, norm_pow, norm_scale]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg u) hu _) (norm_nonneg _)
  have hvan := coeff_decay (c := center t) (u := u) (f := B)
    (fun s hs => hB s (hs.trans hu))
  have hlim := hsmall.sub hvan
  rw [sub_zero] at hlim
  refine hlim.congr fun k => ?_
  unfold discrepancy
  rw [← mul_sub]
  apply congrArg (fun y : ℂ => u^(k+1) * y)
  linear_combination -(hcoe k)

end AHVR.PrimeReconstruction.GPExceedance
