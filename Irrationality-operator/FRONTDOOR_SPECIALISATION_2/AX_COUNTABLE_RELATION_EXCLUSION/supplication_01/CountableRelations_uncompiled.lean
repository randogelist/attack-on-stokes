import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.subspine.SubAxioms_uncompiled

/-! AX07 B07.1--B07.3: countable augmented indices and nonzero finite relations.
Prepared source only; reuses the actual project index instances and the
vendored Option, Finsupp and subtype countability instances. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax07_countable_nonzero_relations
    (K : Type*) [Field K] [Countable K] :
    Countable (AX07NonzeroRelation K) := by
  infer_instance

/-- Discharge the first local sub-axiom from the existing instances. -/
theorem ax07_subax_01_native
    (K : Type*) [Field K] [Countable K] : AX07_SUBAX_01 K :=
  ax07_countable_nonzero_relations K

end NumberTheory.FrontdoorSpecialisation2
