import PARTIAL_SCHANUEL.PolynomialExclusion
import PARTIAL_SCHANUEL.BranchHolomorphy

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

/-- Polynomial evaluation preserves holomorphy, including polynomials
over a countably infinite variable type. -/
theorem rationalPolynomial_analytic {ι : Type} {U : Set ℂ}
    (f : ι → ℂ → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (P : MvPolynomial ι ℚ) :
    AnalyticOnNhd ℂ (fun z => MvPolynomial.aeval (fun i => f i z) P) U := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simpa only [MvPolynomial.aeval_C] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => algebraMap ℚ ℂ a) U)
  | add p q hp hq =>
      convert hp.add hq using 1 <;> ext z <;> simp
  | mul_X p i hp =>
      simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (hf i)

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel
