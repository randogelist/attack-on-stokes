import FDSP2_ANALYTIC_FOUNDATION.GermTransferPrelude
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial

open scoped NumberTheory.FrontdoorSpecialisation2.Hyper

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation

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
      simp only [MvPolynomial.aeval_C]
      rfl
  | add p q hp hq =>
      simp only [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.aeval_X, hp]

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
    exact AnalyticOnNhd.aeval_mvPolynomial hf P
  change (g : Germ NumberTheory.FrontdoorSpecialisation2.Hyper.rightHalf ℂ) = 0 ↔
    (g : Germ (codiscreteWithin U) ℂ) = 0
  rw [Germ.coe_eq, Germ.coe_eq]
  exact analytic_zero_rightHalf_iff_codiscrete hU hOpen hTail hg

/-- Algebraic independence of an analytic observation family is equivalent
for the right-half-plane and codiscrete germ realizations on the common
connected open domain. -/
theorem analytic_germ_algebraicIndependent_iff
    {U : Set ℂ} (hU : IsConnected U) (hOpen : IsOpen U)
    (hTail : ∀ᶠ z in NumberTheory.FrontdoorSpecialisation2.Hyper.rightHalf, z ∈ U)
    {ι : Type*} (f : ι → ℂ → ℂ)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) :
    AlgebraicIndependent ℂ
        (fun i => Filter.Germ.coeRingHom
          NumberTheory.FrontdoorSpecialisation2.Hyper.rightHalf (f i)) ↔
      AlgebraicIndependent ℂ
        (fun i => Filter.Germ.coeRingHom (codiscreteWithin U) (f i)) := by
  rw [algebraicIndependent_iff, algebraicIndependent_iff]
  constructor
  · intro h P hp
    exact h P ((polynomial_relation_transfer hU hOpen hTail f hf P).mpr hp)
  · intro h P hp
    exact h P ((polynomial_relation_transfer hU hOpen hTail f hf P).mp hp)

end NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation

end
