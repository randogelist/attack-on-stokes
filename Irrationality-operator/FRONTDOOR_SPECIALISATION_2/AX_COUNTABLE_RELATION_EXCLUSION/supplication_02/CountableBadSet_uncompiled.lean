import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.supplication_01.CountableRelations_uncompiled

/-! AX07 B07.4: countability of the exceptional set. Only the exact AX06
finite-fibre output and countability of the relation index are used. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax07_relation_fiber_finite
    (b : ℕ) (σ : ℝ) (K : Type*) [Field K] [Algebra K ℂ]
    (hfinite : DirichletFiniteRelationFibers b σ K)
    (g : AX07NonzeroRelation K) :
    (ax07RelationFiber b σ K g).Finite := by
  exact hfinite g.1 g.2

/-- Discharge SUBAX02 by native finite-to-countable conversion and union. -/
theorem ax07_subax_02_native
    (K : Type*) [Field K] [Algebra K ℂ] : AX07_SUBAX_02 K := by
  intro b σ h01 hfinite
  letI : Countable (AX07NonzeroRelation K) := h01
  unfold ax07BadSet
  exact Set.countable_iUnion
    (fun g => (ax07_relation_fiber_finite b σ K hfinite g).countable)

/-- Preserve the existing countable-field helper signature. -/
theorem ax07_badSet_countable
    (b : ℕ) (σ : ℝ) (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hfinite : DirichletFiniteRelationFibers b σ K) :
    Set.Countable (ax07BadSet b σ K) :=
  ax07_subax_02_native K b σ (ax07_subax_01_native K) hfinite

end NumberTheory.FrontdoorSpecialisation2
