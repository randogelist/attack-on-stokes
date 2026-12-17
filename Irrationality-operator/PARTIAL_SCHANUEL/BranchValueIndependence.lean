import PARTIAL_SCHANUEL.ActualAxInstantiation
import PARTIAL_SCHANUEL.PolynomialGermCompatibility

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper
open scoped NumberTheory.FrontdoorSpecialisation2.Hyper

/-- The FDSP₂ branch-value family remains algebraically independent after
embedding its analytic right-half-plane germs into the actual meromorphic
function field on the common branch domain. -/
theorem branchValueElements_algebraicIndependent
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hrho : 0 < rho) (hlambda : 0 < lambda)
    (n : ℕ) (κ : Fin n → ℕ) (hκ : Function.Injective κ) :
    AlgebraicIndependent ℂ
      (fun i : Fin n => branchValueElement b sigma c hb rho lambda hlambda (κ i)
        ⟨branchDomain_connected rho⟩ (branchDomain_codiscrete_neBot rho)) := by
  let hconn : Fact (IsConnected (branchDomain rho)) := ⟨branchDomain_connected rho⟩
  let hne : (codiscreteWithin (branchDomain rho)).NeBot :=
    branchDomain_codiscrete_neBot rho
  let f : Fin n → ℂ → ℂ := fun i =>
    branchFunction b sigma c rho lambda hlambda (κ i)
  let x : Fin n → branchMeromorphicField rho := fun i =>
    branchValueElement b sigma c hb rho lambda hlambda (κ i) hconn hne
  have hAIright : AlgebraicIndependent ℂ
      (fun i : Fin n => branchGerm b sigma c rho lambda hlambda (κ i)) :=
    (branchGerms_independent b sigma c hb rho lambda hrho hlambda).comp κ hκ
  rw [algebraicIndependent_iff]
  intro P hp
  have hpSub : MvPolynomial.aeval (fun i => (x i).1) P = 0 := by
    simpa [x] using congrArg Subtype.val hp
  have hpCod : Filter.Germ.coeRingHom (codiscreteWithin (branchDomain rho))
      (fun z => MvPolynomial.aeval (fun i => f i z) P) = 0 := by
    rw [germ_aeval]
    simpa [x, f, branchValueElement] using hpSub
  have hpRight : Filter.Germ.coeRingHom rightHalf
      (fun z => MvPolynomial.aeval (fun i => f i z) P) = 0 :=
    (polynomial_relation_transfer (branchDomain_connected rho)
      (branchDomain_open rho) (branchDomain_eventually_rightHalf rho)
      f (fun i => branchFunction_analytic b sigma c hb rho lambda hlambda (κ i)) P).mpr hpCod
  have hpRight' : MvPolynomial.aeval
      (fun i : Fin n => branchGerm b sigma c rho lambda hlambda (κ i)) P = 0 := by
    rw [← germ_aeval]
    simpa [f, branchGerm] using hpRight
  exact hAIright.eq_zero_of_aeval_eq_zero P hpRight'

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

end