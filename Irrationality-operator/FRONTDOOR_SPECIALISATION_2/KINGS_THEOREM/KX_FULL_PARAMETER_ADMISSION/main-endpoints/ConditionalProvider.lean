import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.«main-endpoints».Endpoint

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

theorem kx01_endpoint_of_conditions (hAdmission : CoarseCodeAdmission)
    (hSum : FullRangeSummability) : KX01Endpoint :=
  ⟨hAdmission, hSum⟩

end NumberTheory.FrontdoorSpecialisation2.Kings
