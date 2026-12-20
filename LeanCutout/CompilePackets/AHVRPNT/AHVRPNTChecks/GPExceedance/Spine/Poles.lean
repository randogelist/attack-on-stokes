import AHVRPNTChecks.GPExceedance.Spine.Base

/-!
# Local poles of the centered Euler profile

The entire function (s - 1) ζ(s) removes the Euler pole at 1. Its
negative logarithmic derivative has principal part -m / (s - z) at a
zero of order m. The analytic replacement at z is supplied explicitly.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology DirichletCharacter

namespace AHVR.PrimeReconstruction.GPExceedance

private theorem zetaReg_analytic (s : ℂ) : AnalyticAt ℂ zetaReg s :=
  (differentiable_LFunctionTrivChar₁ 1).analyticAt s

private theorem zetaReg_one : zetaReg 1 ≠ 0 :=
  LFunctionTrivChar₁_apply_one_ne_zero 1

private theorem zetaReg_formula {s : ℂ} (hs : s ≠ 1) :
    zetaReg s = (s - 1) * riemannZeta s := by
  rw [zetaReg, LFunctionTrivChar₁, Function.update_of_ne hs,
    LFunctionTrivChar, LFunction_modOne_eq]

private theorem zetaReg_zero {s : ℂ} : zetaReg s = 0 ↔ s ∈ riemannZetaZeros := by
  rw [mem_riemannZetaZeros]
  by_cases hs : s = 1
  · subst s
    exact iff_of_false zetaReg_one riemannZeta_one_ne_zero
  · rw [zetaReg_formula hs, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hs)]

private theorem away_from_point {s z : ℂ} (hs : s ≠ z) : ∀ᶠ u in 𝓝 s, u ≠ z := by
  have hi : ContinuousAt (fun u : ℂ => u) s := continuousAt_id
  exact hi.eventually_ne hs

private theorem regLog_eq_neg (s : ℂ) : regLog s = -logDeriv zetaReg s := by
  rw [regLog, logDeriv_apply, neg_div]

theorem regLog_regular {s : ℂ} (hs : s ∉ riemannZetaZeros) :
    AnalyticAt ℂ regLog s := by
  have ha := zetaReg_analytic s
  exact ha.deriv.neg.div ha (mt zetaReg_zero.mp hs)

private theorem reg_factor (z : ℂ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ h z ≠ 0 ∧
      zetaReg =ᶠ[𝓝 z] fun u => (u - z) ^ analyticOrderNatAt zetaReg z * h u := by
  have hfin : analyticOrderAt zetaReg z ≠ ⊤ := by
    intro ht
    have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z zetaReg_analytic).mp ht
    exact zetaReg_one (congrFun he 1)
  simpa only [smul_eq_mul] using (zetaReg_analytic z).analyticOrderAt_ne_top.mp hfin

private theorem log_shift_pow (z u : ℂ) (m : ℕ) :
    logDeriv (fun w : ℂ => (w - z) ^ m) u = (m : ℂ) / (u - z) := by
  have hd : HasDerivAt (fun w : ℂ => w - z) 1 u := (hasDerivAt_id' u).sub_const z
  rw [logDeriv_fun_pow hd.differentiableAt m, logDeriv_apply, hd.deriv]
  simp only [div_eq_mul_inv, one_mul]

/-- Subtract one principal part. All other points away from the zero set
retain analyticity, even in a disk that contains the point 1. -/
theorem regLog_at_zero {z : ℂ} (hz : z ∈ riemannZetaZeros) :
    ∃ (m : ℕ) (g : ℂ → ℂ), 0 < m ∧
      (∀ s : ℂ, (s = z ∨ s ∉ riemannZetaZeros) → AnalyticAt ℂ g s) ∧
      (∀ s : ℂ, s ≠ z → regLog s = g s - (m : ℂ) / (s - z)) := by
  classical
  obtain ⟨h, ha, hn, he⟩ := reg_factor z
  let m := analyticOrderNatAt zetaReg z
  have hf : zetaReg =ᶠ[𝓝 z] fun u => (u-z)^m * h u := he
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro h0
    have heq : zetaReg z = (z-z)^m * h z := hf.eq_of_nhds
    rw [zetaReg_zero.mpr hz, h0, pow_zero, one_mul] at heq
    exact hn heq.symm
  let g : ℂ → ℂ := fun u =>
    if u = z then -logDeriv h u else regLog u + (m : ℂ) / (u-z)
  have g_off (u : ℂ) (hu : u ≠ z) : g u = regLog u + (m : ℂ) / (u-z) := if_neg hu
  refine ⟨m, g, hm, ?_, ?_⟩
  · intro s hs
    by_cases hsz : s = z
    · subst s
      have hlocal : AnalyticAt ℂ (fun u => -logDeriv h u) z := (ha.deriv.div ha hn).neg
      apply hlocal.congr
      filter_upwards [logDeriv_congr_nhds hf, ha.continuousAt.eventually_ne hn,
        ha.eventually_analyticAt] with u hlog hnu hau
      by_cases huz : u = z
      · subst u
        simp [g]
      · have hp := pow_ne_zero m (sub_ne_zero.mpr huz)
        have hd : DifferentiableAt ℂ (fun w : ℂ => (w-z)^m) u := by fun_prop
        rw [g_off u huz, regLog_eq_neg, hlog,
          logDeriv_mul (f := fun w : ℂ => (w-z)^m) (g := h)
            u hp hnu hd hau.differentiableAt, log_shift_pow]
        ring
    · have hreg := regLog_regular (hs.resolve_left hsz)
      have hid : AnalyticAt ℂ (fun u : ℂ => u) s := analyticAt_id
      have hz' : AnalyticAt ℂ (fun _ : ℂ => z) s := analyticAt_const
      have hc : AnalyticAt ℂ (fun _ : ℂ => (m : ℂ)) s := analyticAt_const
      have hg : AnalyticAt ℂ (fun u => regLog u + (m : ℂ) / (u-z)) s :=
        hreg.add (hc.div (hid.sub hz') (sub_ne_zero.mpr hsz))
      apply hg.congr
      filter_upwards [away_from_point hsz] with u hu
      exact (g_off u hu).symm
  · intro s hs
    rw [g_off s hs, add_sub_cancel_right]

/-- Identify the analytic germ used for pole extraction with the
principal GP moment after subtraction of the continuum term. -/
theorem regLog_euler {s : ℂ} (hs : 1 < s.re) :
    regLog s = primePowerMoment (1 : DirichletCharacter ℂ 1) 0 s - 1 / (s-1) := by
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have he : zetaReg =ᶠ[𝓝 s] fun u => (u - 1) * riemannZeta u := by
    filter_upwards [away_from_point h1] with u hu
    exact zetaReg_formula hu
  have hd : HasDerivAt (fun u : ℂ => u - 1) 1 s := (hasDerivAt_id' s).sub_const 1
  rw [regLog_eq_neg, (logDeriv_congr_nhds he).eq_of_nhds,
    logDeriv_mul (f := fun u : ℂ => u - 1) (g := riemannZeta)
      s (sub_ne_zero.mpr h1) hz hd.differentiableAt
      (differentiableAt_riemannZeta h1), logDeriv_apply, hd.deriv,
    logDeriv_apply, GP4D.moment_zero_principal hs, neg_div]
  ring

end AHVR.PrimeReconstruction.GPExceedance
