import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_02.Worker01AX04Bridge_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.«main-endpoints».Worker01Reduced_uncompiled

/-! Cross-package assembly candidate. AX03 now consumes only the shared
AX04 cubic majorant and inner pointwise comparison. These are explicit
inputs, not new global axioms. The original independence and zero-coordinate
arguments in AX03's frozen proposition are preserved. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax03_worker01_of_ax04_inner_estimates
    (hCubic : AX04_CubicMajorant) (hInner : AX04_InnerComparison) :
    AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT :=
  ax03_worker01_of_majorant_and_expansion
    (ax03_worker01_sub02_from_ax04 hCubic hInner)
    (ax03_worker01_sub03_from_ax04 hCubic hInner)

end NumberTheory.FrontdoorSpecialisation2
