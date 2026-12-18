import FDSP2_CLASSICAL_SCHANUEL_MATCH.PolynomialNontrivial
import FDSP2_ANALYTIC_FOUNDATION.DomainGeometry
import FDSP2_ANALYTIC_FOUNDATION.BranchHolomorphy
import FDSP2_ANALYTIC_FOUNDATION.PolynomialExclusionComplete

/-!
One countable exceptional set excludes every nonzero rational polynomial
relation on the entire countable numerical branch-value sequence.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.ClassicalSchanuelMatch

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper
open NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation
open scoped NumberTheory.FrontdoorSpecialisation2.Hyper

theorem branchValues_numerically_algebraicallyIndependent
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hrho : 0 < rho) (hlambda : 0 < lambda) :
    ∃ E : Set ℂ, E.Countable ∧ E ⊆ branchDomain rho ∧
      ∀ s₀ : ℂ, s₀ ∈ branchDomain rho → s₀ ∉ E →
        AlgebraicIndependent ℚ
          (fun k => branchFunction b sigma c rho lambda hlambda k s₀) := by
  obtain ⟨E, hE, hEU, hAvoid⟩ :=
    rational_polynomial_exclusion_complete
      (branchDomain_connected rho)
      (fun k => branchFunction b sigma c rho lambda hlambda k)
      (by
        intro k
        exact branchFunction_analytic b sigma c hb rho lambda hlambda k)
  refine ⟨E, hE, hEU, ?_⟩
  intro s₀ hs₀ hne
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hPne
  exact (hAvoid s₀ hs₀ hne P
    (branchPolynomial_nontrivial b sigma c hb rho lambda hrho hlambda P hPne)) hP

end NumberTheory.FrontdoorSpecialisation2.ClassicalSchanuelMatch

end
