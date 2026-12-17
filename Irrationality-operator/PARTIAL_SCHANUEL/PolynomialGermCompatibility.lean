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
      simp [MvPolynomial.aeval_C]
  | add p q hp hq =>
      simpa only [map_add, hp, hq] using
        congrArg (Filter.Germ.coeRingHom l) (funext fun z => by simp [MvPolynomial.aeval])
  | mul_X p i hp =>
      simpa only [map_mul, hp] using
        congrArg (Filter.Germ.coeRingHom l) (funext fun z => by simp [MvPolynomial.aeval])

/-- Every rational polynomial relation among analytic branch observations
has the same zero status in the right-half-plane germ and in the
codiscrete meromorphic germ on the common connected domain. -/
theorem polynomial_relation_transfer
    {U : Set ℂ} (hU : IsConnected U) (hOpen : IsOpen U)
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
        convert hp.add hq using 1 <;> ext z <;> simp [g, MvPolynomial.aeval]
    | mul_X p i hp =>
        convert hp.mul (hf i) using 1 <;> ext z <;> simp [g, MvPolynomial.aeval]
  change g =ᶠ[NumberTheory.FrontdoorSpecialisation2.Hyper.rightHalf] 0 ↔
    g =ᶠ[codiscreteWithin U] 0
  exact analytic_zero_rightHalf_iff_codiscrete hU hOpen hTail hg

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

end
