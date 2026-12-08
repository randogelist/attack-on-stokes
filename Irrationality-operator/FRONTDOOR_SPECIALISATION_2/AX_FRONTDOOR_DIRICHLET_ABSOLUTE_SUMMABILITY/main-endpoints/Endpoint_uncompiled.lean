import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Contract_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_04.OuterAbsoluteSummability_uncompiled

/-! Initial AX04 construction. The original interface is preserved.
The proof candidate uses the native FRONTDOOR digit-series endpoint
and the actual shifted Dirichlet series. Native elaboration pending. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- Initial unconditional proof candidate for the existing AX04 interface.
No other research AX is an argument. -/
theorem ax04_native : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY where
  uniform_bound := ax04_uniform_bound
  normSummable := by
    intro b σ hb _ _ c i
    exact ax04_outer_norm_summable b σ hb c i
  summable := by
    intro b σ hb _ _
    exact ax04_outer_summable b σ hb

end NumberTheory.FrontdoorSpecialisation2
