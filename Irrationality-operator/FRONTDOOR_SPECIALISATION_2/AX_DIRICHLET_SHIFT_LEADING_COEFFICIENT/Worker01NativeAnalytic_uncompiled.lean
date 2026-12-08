import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.Worker01SharedAnalytic_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_01.Discharge_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_02.InnerComparison_uncompiled

/-! Independent AX03 native bridge candidate using the shared AX04 proofs.
Only the cubic majorant and inner comparison providers are imported.
AX04's outer digit-series proof and public native assembly are not needed.
The frozen AX03 bridge and all existing owner proof files are unchanged.
Native verification of this exact import chain remains necessary. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- All five local AX03 obligations supplied by the existing proof candidates. -/
theorem ax03_worker01_native : AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT :=
  ax03_worker01_of_ax04_inner_estimates
    ax04_cubicMajorant_provided ax04_innerComparison_provided

end NumberTheory.FrontdoorSpecialisation2
