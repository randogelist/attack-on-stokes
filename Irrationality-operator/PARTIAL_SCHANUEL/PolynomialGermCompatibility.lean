import PARTIAL_SCHANUEL.GermTransferPrelude
import Mathlib.Algebra.MvPolynomial.Basic

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

/-- Polynomial evaluation commutes with passage to filter germs. -/
theorem germ_aeval
    (l : Filter ℂ) {ι : Type*}
    (f : ι → ℂ → ℂ) (P : MvPolynomial ι ℂ) :
    Filter.Germ.coeRingHom l
        (fun z => MvPolynomial.aeval (fun i => f i z) P) =
      MvPolynomial.aeval
        (fun i => Filter.Germ.coeRingHom l (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.aeval_C, map_const]
  | add p q hp hq =>
      simp only [MvPolynomial.aeval_add, map_add, hp, hq]
  | mul_X p i hp =>
      simp only [MvPolynomial.aeval_mul, MvPolynomial.aeval_X, map_mul, hp]

/-- Every rational polynomial relation among analytic branch observations
has the same zero status in the right-half-plane germ and in the
codiscrete meromorphic germ on the common connected domain. -/
theorem polynomial_relation_transfer
    {U : Set ℂ} (hU : IsConnected U)
    (hTail : ∀ᶠ z in NumberTheory.FrontdoorSpecialisation2.Hyper.rightHalf,
      z ∈ U)
    {ι : Type*} (f : ι → ℂ → ℂ)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (P : MvPolynomial ι ℂ) :
    (Filter.Germ.coeRingHom
        NumberTheory.FrontdoorSpecialisation2.Hyper.rightHalf
        (fun z => MvPolynomial.aeval (fun i => f i z) P) = 0) ↔
      (Filter.Germ.coeRingHom (codiscreteWithin U)
        (fun z => MvPolynomial.aeval (fun i => f i z) P) = 0) := by
  let g : ℂ → ℂ := fun z => MvPolynomial.aeval (fun i => f i z) P
  have hg : AnalyticOnNhd ℂ g U := by
    induction P using MvPolynomial.induction_on with
    | C a =>
        simpa [g] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => a) U)
    | add p q hp hq =>
        simpa [g, MvPolynomial.aeval_add] using hp.add hq
    | mul_X p i hp =>
        simpa [g, MvPolynomial.aeval_mul, MvPolynomial.aeval_X] using hp.mul (hf i)
  change g =ᶠ[NumberTheory.FrontdoorSpecialisation2.Hyper.rightHalf] 0 ↔
    g =ᶠ[codiscreteWithin U] 0
  exact analytic_zero_rightHalf_iff_codiscrete hU hTail hg

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

end
