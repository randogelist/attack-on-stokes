import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.Core_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Worker03DirectHandoff_uncompiled

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- The actual AX04 donor is already valid without interior hypotheses. -/
theorem kx01_summability_from_ax04 : FullRangeSummability := by
  intro b σ hb _ _ c i
  exact (ax04_worker03_outer_norm_summable b σ hb c i).of_norm

end NumberTheory.FrontdoorSpecialisation2.Kings
