import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.AnalyticReceiver_uncompiled
import Frontdoor.ProjectAssembly

/-! Prepared source candidate; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Two-input receiver when the actual full parent theorem is supplied
by the existing FRONTDOOR source endpoint. No parent evidence promotion. -/
theorem KINGS_THEOREM_two_analytic_bridges
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hLinear : LinearDominanceFromBounds)
    (hTaylor : TaylorSmallFromGrowth) :
    KINGS_THEOREM_TARGET K :=
  KINGS_THEOREM_analytic_reduced K NumberTheory.Frontdoor.frontdoor_native
    hLinear hTaylor

end NumberTheory.FrontdoorSpecialisation2.Kings
