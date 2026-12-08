import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.supplication_02.CountableBadSet_uncompiled

/-! AX07 B07.5: the complement of the exceptional set is exactly the
linear-independence locus, using the native linearIndependent_iff criterion.
Prepared source; the set identity itself needs no AX06 or Countable K. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Exact characterization of membership in the canonical good set. -/
theorem ax07_mem_goodSet_iff
    (b : ℕ) (σ : ℝ) (K : Type*) [Field K] [Algebra K ℂ]
    (c : FrontdoorCode b σ) :
    c ∈ (ax07BadSet b σ K)ᶜ ↔
      LinearIndependent K (dirichletLWithOne b σ c) := by
  classical
  constructor
  · intro hc
    change c ∉ ax07BadSet b σ K at hc
    rw [linearIndependent_iff]
    intro g hg
    by_contra hne
    apply hc
    change c ∈ ⋃ r : AX07NonzeroRelation K, ax07RelationFiber b σ K r
    exact Set.mem_iUnion.mpr ⟨⟨g, hne⟩, hg⟩
  · intro hLI
    change c ∉ ax07BadSet b σ K
    intro hc
    change c ∈ ⋃ r : AX07NonzeroRelation K, ax07RelationFiber b σ K r at hc
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hc
    exact g.2 ((linearIndependent_iff.mp hLI) g.1 hg)

end NumberTheory.FrontdoorSpecialisation2
