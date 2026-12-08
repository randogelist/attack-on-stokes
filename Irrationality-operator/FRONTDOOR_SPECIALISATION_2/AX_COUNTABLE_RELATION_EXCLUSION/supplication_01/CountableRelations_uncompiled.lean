import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled

/-! AX07 B07.1--B07.3: countable augmented indices and nonzero finite relations.
Prepared source only; reuses the actual project index instances and the
vendored Option, Finsupp and subtype countability instances. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- The nonzero finite relations on the actual augmented Dirichlet index. -/
abbrev AX07NonzeroRelation (K : Type*) [Zero K] :=
  {g : Option DirichletLIndex →₀ K // g ≠ 0}

/-- Countability follows from the existing project Countable DirichletLIndex
instance and the native Option, Finsupp and subtype instances. -/
theorem ax07_countable_nonzero_relations
    (K : Type*) [Field K] [Countable K] :
    Countable (AX07NonzeroRelation K) := by
  infer_instance

end NumberTheory.FrontdoorSpecialisation2
