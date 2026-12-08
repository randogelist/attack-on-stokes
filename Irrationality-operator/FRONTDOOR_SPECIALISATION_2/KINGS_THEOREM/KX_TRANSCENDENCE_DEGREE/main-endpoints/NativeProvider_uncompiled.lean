import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.supplication_03.IndexCardinalityProvider_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.supplication_04.TrdegLowerProvider_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.supplication_05.TrdegUpperProvider_uncompiled

/-! Prepared theorem-backed provider; native elaboration is pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

theorem kx06_native_candidate (K : Type*) [Field K] [Algebra K ℂ] [Countable K] :
    KX06 K :=
  kx06_of_cardinal_bounds K kx06_index_cardinality_candidate
    (kx06_lower_candidate K) (kx06_upper_countable_candidate K)

end NumberTheory.FrontdoorSpecialisation2.Kings
