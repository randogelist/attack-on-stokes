import PAdmissionOZIConditional.Spine.Endpoints

namespace PAdmissionOZIConditional

/-- The logarithmic derivative of a holomorphic zero-free function is
analytic at every point of its domain. -/
theorem analyticAt_neg_deriv_div
    {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 1) (hH0 : H 1 ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => -deriv H z / H z) 1 := by
  have hderiv : AnalyticAt ℂ (deriv H) 1 := hH.deriv
  have hquot : AnalyticAt ℂ (fun z : ℂ => deriv H z / H z) 1 :=
    hderiv.div hH hH0
  simpa only [neg_div] using hquot.neg

/-- A continuous logarithmic derivative has zero normalized Abelian
residue at s=1. -/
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

/-- C₀ witness gives the zero-residue B statement for the same
polynomial and modulus. The residue is that of the fixed KINGS series,
not of an arbitrary existential function. -/
theorem weakKINGSResidue_of_zeroFreeContinuation
    (P : OddZetaPoly) (j : ℕ)
    (hcont : ZeroFreeKINGSContinuationWitness P j) :
    HasZeroWeakKINGSResidue P j := by
  let H : ℂ → ℂ := hcont.continuation
  let Dext : ℝ → ℂ := fun σ =>
    -deriv H (σ : ℂ) / H (σ : ℂ)
  have hHanalytic : AnalyticAt ℂ H 1 :=
    hcont.analytic 1 (by norm_num)
  have hHzero : H 1 ≠ 0 :=
    hcont.zeroFree 1 (by norm_num)
  have hDanalytic : AnalyticAt ℂ
      (fun z : ℂ => -deriv H z / H z) 1 :=
    analyticAt_neg_deriv_div hHanalytic hHzero
  have hDcontinuous : ContinuousAt Dext 1 := by
    exact hDanalytic.continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have hlimit : WeakAbelianLimit Dext :=
    weakAbelianLimit_of_continuousAt hDcontinuous
  have heq : Dext =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      oddZetaKingsLogDerivative P j := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hopen : IsOpen {z : ℂ | 1 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (σ : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simpa using hσ
    have hEq :
        (fun z : ℂ => H z) =ᶠ[𝓝 (σ : ℂ)]
          (fun z : ℂ => oddZetaKingsProduct P j z) := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      exact (hcont.agreesWithInitialProduct z hz).symm
    have hderivEq :
        deriv H (σ : ℂ) =
          deriv (fun z : ℂ => oddZetaKingsProduct P j z) (σ : ℂ) :=
      hEq.deriv_eq
    have hvalueEq :
        H (σ : ℂ) = oddZetaKingsProduct P j (σ : ℂ) :=
      (hcont.agreesWithInitialProduct (σ : ℂ) hσ).symm
    have hinitial :=
      hcont.initialAnalytic.productLogDerivativeIdentity
        (σ : ℂ) (by simpa using hσ)
    change -deriv H (σ : ℂ) / H (σ : ℂ) =
      kingsLogDerivativeSeries
        (oddZetaEval P) (Nat.factorial j) (σ : ℂ)
    rw [hderivEq, hvalueEq]
    exact hinitial.symm
  exact hlimit.congr' heq

/-- Cofinal C₀ implies cofinal B by a closed analytic bridge. -/
theorem weakPolynomialKingsAdmission_of_C0
    (hC0 : StrongPolynomialKGRHZeroFreeCofinal) :
    WeakPolynomialKingsAdmission := by
  intro P hP J hJ
  obtain ⟨j, hJj, hWitness⟩ := hC0 P hP J hJ
  obtain ⟨witness⟩ := hWitness
  exact ⟨j, hJj, weakKINGSResidue_of_zeroFreeContinuation P j witness⟩

end PAdmissionOZIConditional
