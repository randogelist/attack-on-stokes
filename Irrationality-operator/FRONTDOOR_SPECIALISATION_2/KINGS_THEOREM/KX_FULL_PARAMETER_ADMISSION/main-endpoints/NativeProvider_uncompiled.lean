import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_05.DigitGrowthProvider_uncompiled

/-! Prepared theorem-backed provider; native elaboration is pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Exact KX01 proposition with its residual growth input discharged in source. -/
theorem kx01_native_candidate : KX01 :=
  kx01_of_growth kx01_maximal_digit_growth_candidate

end NumberTheory.FrontdoorSpecialisation2.Kings
