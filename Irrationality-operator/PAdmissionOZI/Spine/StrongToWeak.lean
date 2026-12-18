import PAdmissionOZI.Spine.Interfaces

namespace PAdmissionOZI

/-- The logarithmic derivative of a holomorphic zero-free function is
    analytic at every point of its domain. -/
theorem analyticAt_neg_deriv_div
    {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 1) (hH0 : H 1 ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => -deriv H z / H z) 1 := by
  have hderiv : AnalyticAt ℂ (deriv H) 1 := hH.deriv
  have hquot : AnalyticAt ℂ (fun z : ℂ => deriv H z / H z) 1 :=
    hderiv.div hH hH0
  simpa only [neg_div] using hquot.neg

theorem weakAbelianLimit_of_continuousAt
    {D : ℝ → ℂ} (hD : ContinuousAt D 1) :
    WeakAbelianLimit D := by
  have hid :
      Filter.Tendsto (fun x : ℝ => x)
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 1) :=
    tendsto_id.mono_left inf_le_left
  have hreal :
      Filter.Tendsto (fun x : ℝ => x - 1)
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (0 : ℝ)) := by
    simpa using (hid.sub_const (1 : ℝ))
  have hleft :
      Filter.Tendsto (fun x : ℝ => ((x - 1 : ℝ) : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (0 : ℂ)) := by
    simpa using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
  have hright :
      Filter.Tendsto D (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (D 1)) :=
    hD.tendsto.comp hid
  change Filter.Tendsto
    (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * D σ)
    (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (0 : ℂ))
  simpa using hleft.mul hright

theorem strongKGRH_implies_weakKings
    (S : ObservableSystem)
    (hC : StrongKGRHCofinal S) :
    WeakKingsCofinal S := by
  intro f hf J hJ2
  obtain ⟨j, hJ, hcertNE⟩ := hC f hf J hJ2
  refine ⟨j, hJ, ?_⟩
  obtain ⟨hcert⟩ := hcertNE
  let Dext : ℝ → ℂ := fun σ =>
    -deriv hcert.continuation (σ : ℂ) /
      hcert.continuation (σ : ℂ)
  have hHanalytic : AnalyticAt ℂ hcert.continuation 1 :=
    hcert.holomorphicOnCriticalHalfPlane 1 (by norm_num)
  have hHzero : hcert.continuation 1 ≠ 0 :=
    hcert.zeroFreeOnCriticalHalfPlane 1 (by norm_num)
  have hDanalytic : AnalyticAt ℂ
      (fun z : ℂ =>
        -deriv hcert.continuation z / hcert.continuation z) 1 :=
    analyticAt_neg_deriv_div hHanalytic hHzero
  have hDext : ContinuousAt Dext 1 := by
    exact hDanalytic.continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have hlim : WeakAbelianLimit Dext :=
    weakAbelianLimit_of_continuousAt hDext
  have heq : Dext =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      S.twistedLogDerivative f j := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hhalf : (1 / 2 : ℝ) < σ := by
      change 1 < σ at hσ
      linarith
    have hcont :=
      hcert.continuedLogDerivative_eq_logderiv
        (σ : ℂ) (by simpa using hhalf)
    calc
      Dext σ = hcert.continuedLogDerivative (σ : ℂ) := hcont.symm
      _ = S.twistedLogDerivative f j σ :=
        (hcert.agreesWithInitialLogDerivative σ hσ).symm
  exact hlim.congr' heq

end PAdmissionOZI
