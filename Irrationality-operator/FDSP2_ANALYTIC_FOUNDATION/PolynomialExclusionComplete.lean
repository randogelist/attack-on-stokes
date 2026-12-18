import FDSP2_ANALYTIC_FOUNDATION.PolynomialHolomorphy
import FDSP2_ANALYTIC_FOUNDATION.PolynomialExclusion

open Set

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation

/-- One countable exceptional set preserves every rational polynomial
relation test that is nonzero as an analytic function. -/
theorem rational_polynomial_exclusion_complete
    {ι : Type} [Countable ι] {U : Set ℂ}
    (hU : IsConnected U) (f : ι → ℂ → ℂ)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) :
    ∃ E : Set ℂ, E.Countable ∧ E ⊆ U ∧
      ∀ z ∈ U, z ∉ E → ∀ P : MvPolynomial ι ℚ,
        (∃ x ∈ U, MvPolynomial.aeval (fun i => f i x) P ≠ 0) →
        MvPolynomial.aeval (fun i => f i z) P ≠ 0 := by
  apply rational_polynomial_exclusion hU f
  intro P
  exact rationalPolynomial_analytic f hf P

end NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation
