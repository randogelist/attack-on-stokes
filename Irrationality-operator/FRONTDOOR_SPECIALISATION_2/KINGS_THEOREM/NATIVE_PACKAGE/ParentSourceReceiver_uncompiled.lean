import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.Reduced_Target_Theorem
import Frontdoor.ProjectAssembly

/-! Prepared theorem-backed provider; native elaboration is pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Optional direct parent-source route. This imports frontdoor_native as a
theorem term, without making any new claim about its evidence. -/
theorem KINGS_THEOREM_from_parent_source
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hLinear : LinearDominanceFromBounds)
    (hTaylor : TaylorSmallFromGrowth)
    (hDescent : DerivativeDescent) :
    KINGS_THEOREM_TARGET K :=
  KINGS_THEOREM_reduced K NumberTheory.Frontdoor.frontdoor_native
    hLinear hTaylor hDescent

end NumberTheory.FrontdoorSpecialisation2.Kings
