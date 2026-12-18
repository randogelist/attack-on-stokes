import PAdmissionOZI.Spine.Interfaces

namespace PAdmissionOZI

theorem weakAbelianLimit_of_continuousAt
    {D : ℝ → ℂ} (hD : ContinuousAt D 1) :
    WeakAbelianLimit D := by
  have hid :
      Tendsto (fun x : ℝ => x)
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 1) :=
    tendsto_id.mono_left inf_le_left
  have hreal :
      Tendsto (fun x : ℝ => x - 1)
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (0 : ℝ)) := by
    simpa using (hid.sub_const (1 : ℝ))
  have hleft :
      Tendsto (fun x : ℝ => ((x - 1 : ℝ) : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (0 : ℂ)) := by
    simpa using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
  have hright :
      Tendsto D (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (D 1)) :=
    hD.tendsto.comp hid
  change Tendsto
    (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * D σ)
    (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (0 : ℂ))
  simpa using hleft.mul hright

theorem strongKGRH_implies_weakKings
    (S : ObservableSystem)
    (hC : StrongKGRHCofinal S) :
    WeakKingsCofinal S := by
  intro f hf J hJ2
  obtain ⟨j, hJ, hcert⟩ := hC f hf J hJ2
  refine ⟨j, hJ, ?_⟩
  let Dext : ℝ → ℂ := fun σ =>
    hcert.continuedLogDerivative (σ : ℂ)
  have hDext : ContinuousAt Dext 1 := by
    exact hcert.continuedLogDerivativeAnalyticAtOne.continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have hlim : WeakAbelianLimit Dext :=
    weakAbelianLimit_of_continuousAt hDext
  have heq : Dext =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      S.twistedLogDerivative f j := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hcert.agreesWithInitialLogDerivative σ hσ).symm
  exact hlim.congr' heq

end PAdmissionOZI
