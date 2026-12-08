import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Subspine_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_01.Discharge_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_02.InnerComparison_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_03.Discharge_uncompiled

/-! AX04 discharge facade. Each local obligation has an independent
provider module. Preserve the three public discharge theorem signatures.
Prepared source; no native work pass is asserted. -/

noncomputable section
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax04_cubicMajorant_native : AX04_CubicMajorant :=
  ax04_cubicMajorant_provided

theorem ax04_innerComparison_native : AX04_InnerComparison :=
  ax04_innerComparison_provided

theorem ax04_digitNorm_native : AX04_DigitNorm :=
  ax04_digitNorm_provided

end NumberTheory.FrontdoorSpecialisation2
