import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.subspine.SubAxioms_uncompiled

/-! Independent conditional AX07 assembly. The endpoint proposition is
relocated here unchanged, so the assembly can be checked without importing
the numbered local proof providers. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Abstract countable exclusion using the exact Option-index fiber type. -/
def AX_COUNTABLE_RELATION_EXCLUSION
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K] : Prop :=
  ∀ b σ, DirichletFiniteRelationFibers b σ K →
    ∃ G : Set (FrontdoorCode b σ),
      Set.Countable Gᶜ ∧
      ∀ c ∈ G, LinearIndependent K (dirichletLWithOne b σ c)

/-- Assemble the exact AX07 endpoint from its three explicit sub-axioms. -/
theorem AX_COUNTABLE_RELATION_EXCLUSION_of_subaxioms
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (h01 : AX07_SUBAX_01 K)
    (h02 : AX07_SUBAX_02 K)
    (h03 : AX07_SUBAX_03 K) :
    AX_COUNTABLE_RELATION_EXCLUSION K := by
  intro b σ hfinite
  refine ⟨(ax07BadSet b σ K)ᶜ, ?_, ?_⟩
  · simpa only [compl_compl] using h02 b σ h01 hfinite
  · intro c hc
    exact (h03 b σ c).mp hc

end NumberTheory.FrontdoorSpecialisation2
