import FDSP2_CLASSICAL_SCHANUEL_MATCH.Functional
import FDSP2_ANALYTIC_FOUNDATION.DomainGeometry
import FDSP2_ANALYTIC_FOUNDATION.BranchHolomorphy
import FDSP2_ANALYTIC_FOUNDATION.PolynomialGermCompatibility
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
A nonzero rational polynomial relation on the common branch domain would
give a complex-coefficient relation among right-half-plane germs. The
existing analytic germ-transfer theorem and FDSP2 independence exclude it.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.ClassicalSchanuelMatch

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper
open NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation
open scoped NumberTheory.FrontdoorSpecialisation2.Hyper

theorem branchPolynomial_nontrivial
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hrho : 0 < rho) (hlambda : 0 < lambda)
    (P : MvPolynomial ℕ ℚ) (hP : P ≠ 0) :
    ∃ s ∈ branchDomain rho,
      MvPolynomial.aeval
        (fun k => branchFunction b sigma c rho lambda hlambda k s) P ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  let PC : MvPolynomial ℕ ℂ := P.map (algebraMap ℚ ℂ)
  have hPC : PC ≠ 0 := by
    intro hzero
    apply hP
    exact MvPolynomial.map_injective (algebraMap ℚ ℂ)
      (algebraMap ℚ ℂ).injective hzero
  let f : ℕ → ℂ → ℂ := fun k =>
    branchFunction b sigma c rho lambda hlambda k
  have hf : ∀ k, AnalyticOnNhd ℂ (f k) (branchDomain rho) := by
    intro k
    exact branchFunction_analytic b sigma c hb rho lambda hlambda k
  have hCod :
      Filter.Germ.coeRingHom (codiscreteWithin (branchDomain rho))
        (fun s => MvPolynomial.aeval (fun k => f k s) PC) = 0 := by
    rw [Germ.coe_eq]
    filter_upwards [Filter.self_mem_codiscreteWithin (branchDomain rho)] with s hs
    simpa [PC, MvPolynomial.aeval_map_algebraMap] using h s hs
  have hRight :
      Filter.Germ.coeRingHom rightHalf
        (fun s => MvPolynomial.aeval (fun k => f k s) PC) = 0 :=
    (polynomial_relation_transfer
      (branchDomain_connected rho) (branchDomain_open rho)
      (branchDomain_eventually_rightHalf rho) f hf PC).mpr hCod
  have hGerm :
      MvPolynomial.aeval
        (fun k => branchGerm b sigma c rho lambda hlambda k) PC = 0 := by
    rw [← germ_aeval]
    simpa [f, branchGerm] using hRight
  exact hPC ((selectedBranchGerms_independent
    b sigma c hb rho lambda hrho hlambda)
    .eq_zero_of_aeval_eq_zero PC hGerm)

end NumberTheory.FrontdoorSpecialisation2.ClassicalSchanuelMatch

end
