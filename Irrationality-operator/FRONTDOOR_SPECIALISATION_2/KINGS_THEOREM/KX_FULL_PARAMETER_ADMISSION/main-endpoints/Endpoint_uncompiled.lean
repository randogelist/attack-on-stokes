import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.«main-endpoints».Endpoint
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_01.FullCodeAdmission_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_02.FullSummability_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_03.DigitBounds_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_04.DigitGrowth_uncompiled

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

structure KX01 : Prop where
  admission : FullCodeAdmission
  summability : FullRangeSummability
  bounds : FullDigitBounds
  growth : MaximalDigitGrowth

theorem kx01_of_growth (hGrowth : MaximalDigitGrowth) : KX01 :=
  ⟨kx01_admission_from_frontdoor, kx01_summability_from_ax04,
    kx01_digit_bounds_from_frontdoor, hGrowth⟩

/-- Detailed KX01 supplies the exact coarse public endpoint. -/
theorem kx01_endpoint_of_detailed (h : KX01) : KX01Endpoint :=
  ⟨h.admission, h.summability⟩

end NumberTheory.FrontdoorSpecialisation2.Kings
