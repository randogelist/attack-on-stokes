import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.«main-endpoints».AnalyticConditionalProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_02.LinearDominance_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_03.TaylorRemainder_uncompiled

/-! KX03 scoped construction. Prepared source; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

theorem kx03_of_nodes (h₁ : KX01) (h₂ : KX02)
    (hLin : LinearDominanceFromBounds) (hTaylor : TaylorSmallFromGrowth) : KX03 :=
  kx03_of_linear_and_taylor (hLin h₁ h₂) (hTaylor h₁)

end NumberTheory.FrontdoorSpecialisation2.Kings
