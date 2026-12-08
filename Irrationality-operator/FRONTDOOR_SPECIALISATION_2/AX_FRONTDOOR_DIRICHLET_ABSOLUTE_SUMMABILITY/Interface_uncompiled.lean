import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.Interface_uncompiled

/-! Prepared AX interface; all research inputs are explicit propositions.
Native elaboration and proof verification have not been performed. -/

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

end NumberTheory.FrontdoorSpecialisation2
