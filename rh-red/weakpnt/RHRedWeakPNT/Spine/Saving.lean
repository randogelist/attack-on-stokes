import RHRedWeakPNT.Spine.Strip
import RHRedWeakPNT.Spine.Principal
import RHRedWeakPNT.Spine.Disc
import RHRedWeakPNT.Spine.Parts
import RHRedWeakPNT.Spine.Budget
import RHRedWeakPNT.Spine.Perron

/-! The Perron line is never moved. To avoid a logarithmic integral in
the final error we allow the full length 2T and use 2(D+4) integrations
by parts. Cauchy estimates retain the endpoint gain 1/T at every step. -/

namespace RHRedWeakPNT
open Filter

private theorem perron_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x T : ℝ) :
    ‖perronMain χ x T‖ ≤ ‖∫ t in (-T)..T, phase x t * amp χ (line x t)‖ := by
  have he : perronMain χ x T = (1 / (2 * Real.pi) : ℂ) *
      ∫ t in (-T)..T, phase x t * amp χ (line x t) := by
    unfold perronMain
    apply congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℂ) * z)
    apply intervalIntegral.integral_congr
    intro t _
    unfold amp phase line
    ring
  have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  rw [he, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hpi

theorem perron_saving : PerronSaving := by
  intro A D
  let J := 2 * (D + 4)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (((J + 1 : ℕ) : ℝ) * (2 * Real.exp 1))),
    Real.tendsto_log_atTop.eventually (strip A (D + 4) J)] with x hx h1 hbig hs
  obtain ⟨R, hr, hf, hL, hS⟩ := hs
  intro q _ χ hq hχ
  let T := Real.log x ^ (D + 4)
  have hT : 1 ≤ T := one_le_pow₀ h1
  have hR : 4 ≤ R := by linarith
  have h16 : R ^ 16 ≤ Real.log x :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ R) (show 16 ≤ 18 + 16 * J by omega)).trans hL
  have hd := disc χ hχ x T R hx hT hR h16 (principal q R hR) (hS q hq)
  obtain ⟨F, he, hF, hk, hEnds⟩ := jets χ hχ x T R J hx hT hR hf hL hd
  have hx0 := (zero_lt_one.trans hx).le
  have h := parts_bound (phase x) F (freq x) T (Real.exp 1 * x) (Real.log x) J
    (by rw [freq_norm hx]; exact h1) hT (by positivity) (Real.log_pos hx).le
    (phase_deriv hx) (fun t => (phase_norm hx t).le) hF hk hEnds
  rw [freq_norm hx, he] at h
  exact (perron_norm χ x T).trans (h.trans (parts_budget D x (Real.log x) hx0 h1 hbig))

/-- Uniform in every modulus below the logarithmic cutoff. Only the
character restriction is needed at this step. -/
theorem twisted_saving : TwistedSaving := twisted_of_perron perron_saving

end RHRedWeakPNT
