import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_04.OuterAbsoluteSummability_uncompiled

/-! Initial AX04 construction. The original interface is preserved.
The proof candidate uses the native FRONTDOOR digit-series endpoint
and the actual shifted Dirichlet series. Native elaboration pending. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- The uniform L-bound and absolute outer convergence. Norm summability
is stated explicitly, rather than identifying it with complex summability. -/
structure AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY : Prop where
  uniform_bound : ∀ i r, ‖dirichletLValue i r‖ ≤ dirichletLBound
  normSummable : ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
    ∀ (c : FrontdoorCode b σ) (i : DirichletLIndex),
      Summable (fun j : ℕ => ‖dirichletLTerm b σ c i j‖)
  summable : ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
    DirichletLSeriesSummable b σ

/-- Initial unconditional proof candidate for the existing AX04 interface.
No other research AX is an argument. -/
theorem ax04_native : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY where
  uniform_bound := ax04_uniform_bound
  normSummable := by
    intro b σ hb _ _ c i
    exact ax04_outer_norm_summable b σ hb c i
  summable := by
    intro b σ hb _ _
    exact ax04_outer_summable b σ hb

end NumberTheory.FrontdoorSpecialisation2
