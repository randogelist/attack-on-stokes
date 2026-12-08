import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.supplication_03.GoodSetIndependence_uncompiled

/-! AX07 public endpoint, assembled from the three local supplications.
The original proposition and theorem name are retained exactly.
All new Lean source is uncompiled. -/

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

/-- Construct the canonical co-countable good set from the actual AX06 output.
This is the local modular assembly of the existing shared proof. -/
theorem AX_COUNTABLE_RELATION_EXCLUSION_of_endpoint
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K] :
    AX_COUNTABLE_RELATION_EXCLUSION K := by
  intro b σ h
  refine ⟨(ax07BadSet b σ K)ᶜ, ?_, ?_⟩
  · simpa using ax07_badSet_countable b σ K h
  · intro c hc
    exact (ax07_mem_goodSet_iff b σ K c).mp hc

end NumberTheory.FrontdoorSpecialisation2
