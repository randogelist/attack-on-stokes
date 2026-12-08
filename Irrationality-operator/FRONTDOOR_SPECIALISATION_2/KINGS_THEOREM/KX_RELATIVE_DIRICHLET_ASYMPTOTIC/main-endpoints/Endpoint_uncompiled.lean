import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.supplication_02.RelativeBand_uncompiled

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

abbrev KX02 : Prop := RelativeShiftBand

theorem kx02_of_band_extraction (hBand : RelativeBandExtraction) : KX02 :=
  hBand kx02_leading_from_ax03

end NumberTheory.FrontdoorSpecialisation2.Kings
