import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled

/-! Shared AX07 definitions. This module imports no AX07 proof provider.
The definitions are relocated from supplications 01 and 02 unchanged. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- The nonzero finite relations on the actual augmented Dirichlet index. -/
abbrev AX07NonzeroRelation (K : Type*) [Zero K] :=
  {g : Option DirichletLIndex →₀ K // g ≠ 0}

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

end NumberTheory.FrontdoorSpecialisation2
