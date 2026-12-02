import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! The cutoff rate on the boundary path used for prime-power reconstruction. -/

noncomputable section

open Filter Topology

namespace AHVR.PrimeReconstruction

/-- The exponent loss permitted by partial summation at the moving abscissa. -/
def primeTailRate (k X : ℕ) : ℝ :=
  (Real.sqrt (Real.log (X : ℝ))) ^ k * Real.exp (-(Real.sqrt (Real.log (X : ℝ))))

theorem primeTailRate_nonneg (k X : ℕ) : 0 ≤ primeTailRate k X :=
  mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.exp_pos _).le

theorem sqrtLogCutoff_tendsto_atTop :
    Tendsto (fun X : ℕ => Real.sqrt (Real.log (X : ℝ))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem primeTailRate_tendsto_zero (k : ℕ) :
    Tendsto (primeTailRate k) atTop (𝓝 0) :=
  (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp sqrtLogCutoff_tendsto_atTop

theorem scaled_primeTailRate_tendsto_zero (C : ℝ) (k : ℕ) :
    Tendsto (fun X => C * primeTailRate k X) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := C)).mul (primeTailRate_tendsto_zero k)

/-- At positive cutoffs this is exactly the usual Dirichlet tail factor
`X^{-1/√log X}`, with no movement of limits. -/
theorem rpow_neg_inv_sqrt_log_eq {x : ℝ} (hx : 1 < x) :
    x ^ (-(Real.sqrt (Real.log x))⁻¹) = Real.exp (-Real.sqrt (Real.log x)) := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hroot : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.2 hlog).ne'
  have hcancel : Real.log x * (Real.sqrt (Real.log x))⁻¹ = Real.sqrt (Real.log x) := calc
    _ = (Real.sqrt (Real.log x)) ^ 2 * (Real.sqrt (Real.log x))⁻¹ :=
      congrArg (fun y : ℝ => y * (Real.sqrt (Real.log x))⁻¹) (Real.sq_sqrt hlog.le).symm
    _ = _ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hroot, mul_one]
  rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hx), mul_neg, hcancel]

/-- A uniform estimate of this size, of any fixed polynomial degree in
`√log X`, gives uniform vanishing on the specified height set. -/
theorem uniform_error_of_primeTailRate {α : Type*} (S : Set α) (err : ℕ → α → ℝ)
    (C : ℝ) (k : ℕ)
    (h : ∀ᶠ X : ℕ in atTop, ∀ t ∈ S, |err X t| ≤ C * primeTailRate k X) :
    TendstoUniformlyOn err (fun _ => 0) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [h, (scaled_primeTailRate_tendsto_zero C k).eventually (gt_mem_nhds hε)]
    with X hX hsmall
  intro t ht
  simpa only [Real.dist_eq, zero_sub, abs_neg] using (hX t ht).trans_lt hsmall

/-- The other term in Abel summation, evaluated at the finite endpoint. -/
theorem eventually_mellin_endpoint_bound {E : ℝ → ℂ} {L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hE : ∀ᶠ X : ℕ in atTop, ‖E X‖ ≤
      C * (L + Real.log X) ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∀ s : ℂ,
      s.re = 1 / 2 + (Real.sqrt (Real.log (X : ℝ)))⁻¹ →
      ‖(X : ℂ) ^ (-s) * E X‖ ≤ C * (L + 1) ^ 2 * primeTailRate 5 X := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), sqrtLogCutoff_tendsto_atTop.eventually_ge_atTop 1,
      hE] with X hX hroot herr
  intro s hs
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hx0 := zero_lt_one.trans hx
  change 1 ≤ Real.sqrt (Real.log (X : ℝ)) at hroot
  have hnorm : ‖(X : ℂ) ^ (-s)‖ = (X : ℝ) ^ (-s).re := by
    simpa only [Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hx0 (-s)
  have hfac : (X : ℝ) ^ (-s).re * (X : ℝ) ^ (1 / 2 : ℝ) =
      Real.exp (-Real.sqrt (Real.log (X : ℝ))) := by
    rw [← Real.rpow_add hx0, Complex.neg_re, hs,
      show -(1 / 2 + (Real.sqrt (Real.log (X : ℝ)))⁻¹) + 1 / 2 =
        -(Real.sqrt (Real.log (X : ℝ)))⁻¹ by ring,
      rpow_neg_inv_sqrt_log_eq hx]
  rw [norm_mul, hnorm]
  calc
    _ ≤ (X : ℝ) ^ (-s).re * (C * (L + Real.log X) ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left herr (Real.rpow_nonneg hx0.le _)
    _ = C * (L + Real.log X) ^ 2 * Real.exp (-Real.sqrt (Real.log (X : ℝ))) := by
      rw [← hfac]
      ring
    _ ≤ _ := by
      unfold primeTailRate
      set u : ℝ := Real.sqrt (Real.log (X : ℝ)) with hu
      have hu2 : u ^ 2 = Real.log (X : ℝ) := Real.sq_sqrt (Real.log_pos hx).le
      rw [← hu2, ← mul_assoc (C * _) (u ^ 5)]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      have hp (k : ℕ) (hk : k ≤ 5) : u ^ k ≤ u ^ 5 := pow_le_pow_right₀ hroot hk
      have h0 : 1 ≤ u ^ 5 := by simpa only [pow_zero] using hp 0 (by decide)
      calc
        (L + u ^ 2) ^ 2 = L ^ 2 * 1 + (2 * L) * u ^ 2 + u ^ 4 := by ring
        _ ≤ L ^ 2 * u ^ 5 + (2 * L) * u ^ 5 + u ^ 5 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (sq_nonneg L))
            (mul_le_mul_of_nonneg_left (hp 2 (by decide)) (by positivity))) (hp 4 (by decide))
        _ = _ := by ring

end AHVR.PrimeReconstruction
