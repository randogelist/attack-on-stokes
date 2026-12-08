import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.supplication_03.RelativeBandProvider_uncompiled

/-! Prepared theorem-backed provider; native elaboration is pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

theorem kx02_native_candidate : KX02 :=
  kx02_of_band_extraction kx02_relative_band_extraction_candidate

end NumberTheory.FrontdoorSpecialisation2.Kings
