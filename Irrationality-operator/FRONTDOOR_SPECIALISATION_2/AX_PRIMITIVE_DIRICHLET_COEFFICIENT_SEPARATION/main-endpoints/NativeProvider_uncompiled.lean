import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_01.CoefficientLaws_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.supplication_05.IndexRecovery_uncompiled

/-! AX02 initial source construction. Native elaboration pending. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- The existing AX02 proposition, with all four fields assembled. -/
theorem ax02_native : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION where
  zero := ax02_coefficient_zero
  one := ax02_coefficient_one
  mul := ax02_coefficient_mul
  injective := ax02_coefficient_injective

end NumberTheory.FrontdoorSpecialisation2
