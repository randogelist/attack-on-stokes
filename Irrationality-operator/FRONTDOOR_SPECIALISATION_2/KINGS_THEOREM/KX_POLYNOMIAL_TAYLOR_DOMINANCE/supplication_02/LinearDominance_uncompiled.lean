import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_01.PolynomialCore_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_02.RelativeLinearEndpoint

/-! KX03 scoped construction. Prepared source; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

def LinearDominanceFromBounds : Prop := KX01 → KX02 → RelativeLinearSeparation

end NumberTheory.FrontdoorSpecialisation2.Kings
