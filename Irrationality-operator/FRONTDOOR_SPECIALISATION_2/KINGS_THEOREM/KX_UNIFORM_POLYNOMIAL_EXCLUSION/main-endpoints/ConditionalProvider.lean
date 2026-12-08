import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.«main-endpoints».Endpoint
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.supplication_02.FullCodeExclusion

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

theorem kx05_endpoint_of_fibers (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (h₄ : KX04) : KX05Endpoint K :=
  kx05_full_code_exclusion K h₄

end NumberTheory.FrontdoorSpecialisation2.Kings
