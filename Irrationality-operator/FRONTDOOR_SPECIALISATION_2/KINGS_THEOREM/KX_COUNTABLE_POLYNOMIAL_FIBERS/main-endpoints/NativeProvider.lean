import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.«main-endpoints».ConditionalProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.«main-endpoints».NativeProvider_uncompiled

/-! KX04 bridge target. This consumes the stable KX03 isolation statement,
not its detailed proof implementation. No additional research premise is
needed. Native work-pass evidence must be separately recorded. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

/-- The exact countability bridge consumed by the aligned KINGS spine. -/
theorem kx04_native : KX04CountabilityBridge :=
  fun hIso => kx04_from_isolation_candidate hIso

end NumberTheory.FrontdoorSpecialisation2.Kings
