import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.supplication_01.CountableRelations_uncompiled

/-! AX07 B07.4: the countable exceptional set of nonzero relations.
The only fibre premise is the actual FDSP2 AX06 output.
Prepared source; no new research premise. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- The zero fibre of one nonzero finitely supported relation. -/
def ax07RelationFiber
    (b : ℕ) (σ : ℝ) (K : Type*) [Field K] [Algebra K ℂ]
    (g : AX07NonzeroRelation K) : Set (FrontdoorCode b σ) :=
  {c | Finsupp.linearCombination K (dirichletLWithOne b σ c) g.1 = 0}

/-- The exceptional set is the union over all nonzero finite relations. -/
def ax07BadSet
    (b : ℕ) (σ : ℝ) (K : Type*) [Field K] [Algebra K ℂ] :
    Set (FrontdoorCode b σ) :=
  ⋃ g : AX07NonzeroRelation K, ax07RelationFiber b σ K g

/-- AX06 supplies finite fibres, with the exact original relation type. -/
theorem ax07_relation_fiber_finite
    (b : ℕ) (σ : ℝ) (K : Type*) [Field K] [Algebra K ℂ]
    (hfinite : DirichletFiniteRelationFibers b σ K)
    (g : AX07NonzeroRelation K) :
    (ax07RelationFiber b σ K g).Finite := by
  exact hfinite g.1 g.2

/-- Native finite-to-countable conversion followed by a countable union. -/
theorem ax07_badSet_countable
    (b : ℕ) (σ : ℝ) (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hfinite : DirichletFiniteRelationFibers b σ K) :
    Set.Countable (ax07BadSet b σ K) := by
  letI : Countable (AX07NonzeroRelation K) :=
    ax07_countable_nonzero_relations K
  unfold ax07BadSet
  exact Set.countable_iUnion
    (fun g => (ax07_relation_fiber_finite b σ K hfinite g).countable)

end NumberTheory.FrontdoorSpecialisation2
