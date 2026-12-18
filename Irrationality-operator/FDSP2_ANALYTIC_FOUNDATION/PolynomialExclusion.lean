import FDSP2_ANALYTIC_FOUNDATION.PolynomialCountability
import FDSP2_ANALYTIC_FOUNDATION.CountableExclusion

open Set

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation

/-- Countable exclusion for the entire rational polynomial test space.
Analyticity of the evaluation functions is a separate PS12 obligation. -/
theorem rational_polynomial_exclusion {ι : Type} [Countable ι]
    {U : Set ℂ} (hU : IsConnected U) (f : ι → ℂ → ℂ)
    (ha : ∀ P : MvPolynomial ι ℚ,
      AnalyticOnNhd ℂ (fun z => MvPolynomial.aeval (fun i => f i z) P) U) :
    ∃ E : Set ℂ, E.Countable ∧ E ⊆ U ∧
      ∀ z ∈ U, z ∉ E → ∀ P : MvPolynomial ι ℚ,
        (∃ x ∈ U, MvPolynomial.aeval (fun i => f i x) P ≠ 0) →
        MvPolynomial.aeval (fun i => f i z) P ≠ 0 := by
  letI : Countable (MvPolynomial ι ℚ) := rationalPolynomial_countable ι
  exact countable_nonzero_test_exclusion hU
    (fun P z => MvPolynomial.aeval (fun i => f i z) P) ha

end NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation
