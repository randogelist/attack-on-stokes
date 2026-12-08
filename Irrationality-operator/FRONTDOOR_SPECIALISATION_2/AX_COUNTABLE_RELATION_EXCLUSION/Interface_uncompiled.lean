import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled

/-! Prepared AX interface; all research inputs are explicit propositions.
Native elaboration and proof verification have not been performed. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- Abstract countable exclusion using the exact Option-index fiber type. -/
def AX_COUNTABLE_RELATION_EXCLUSION
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K] : Prop :=
  ∀ b σ, DirichletFiniteRelationFibers b σ K →
    ∃ G : Set (FrontdoorCode b σ),
      Set.Countable Gᶜ ∧
      ∀ c ∈ G, LinearIndependent K (dirichletLWithOne b σ c)

/-- Reuse the prepared countability proof; this bridge is also uncompiled. -/
theorem AX_COUNTABLE_RELATION_EXCLUSION_of_endpoint
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K] :
    AX_COUNTABLE_RELATION_EXCLUSION K := by
  intro b σ h
  exact exists_coCountable_codes_of_finite_relation_fibers b σ K h

end NumberTheory.FrontdoorSpecialisation2
