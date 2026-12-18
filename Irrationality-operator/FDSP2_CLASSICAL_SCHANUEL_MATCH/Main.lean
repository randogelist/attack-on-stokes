import FDSP2_CLASSICAL_SCHANUEL_MATCH.SchanuelTransfer
import FDSP2_ANALYTIC_FOUNDATION.DomainGeometry

/-!
# FDSP2_CLASSICAL_SCHANUEL_MATCH

For one fixed admissible FDSP2 branch construction, a single countable
exceptional set works for every finite injective selection of branch indices.
The resulting tuple satisfies exactly the classical Schanuel lower bound n.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.ClassicalSchanuelMatch

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper
open NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation

theorem FDSP2_CLASSICAL_SCHANUEL_MATCH
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hrho : 0 < rho) (hlambda : 0 < lambda) :
    ∃ E : Set ℂ, E.Countable ∧ E ⊆ branchDomain rho ∧
      ∀ s₀ : ℂ, s₀ ∈ branchDomain rho → s₀ ∉ E →
        ∀ n : ℕ, 0 < n → ∀ k : Fin n → ℕ, Function.Injective k →
          ClassicalSchanuelBound b sigma c rho lambda hlambda s₀ n k := by
  obtain ⟨E, hE, hEU, hAI⟩ :=
    branchValues_numerically_algebraicallyIndependent
      b sigma c hb rho lambda hrho hlambda
  refine ⟨E, hE, hEU, ?_⟩
  intro s₀ hs₀ hne n hn k hk
  exact finiteObservationField_classicalSchanuelBound
    b sigma c rho lambda hlambda s₀ n k
    ((hAI s₀ hs₀ hne).comp k hk)

end NumberTheory.FrontdoorSpecialisation2.ClassicalSchanuelMatch

end
