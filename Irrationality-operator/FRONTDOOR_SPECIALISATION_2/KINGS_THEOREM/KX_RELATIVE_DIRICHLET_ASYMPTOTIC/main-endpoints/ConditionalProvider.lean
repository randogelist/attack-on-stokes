import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.«main-endpoints».Endpoint

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Broad first-pass bridge; the actual AX03 source may later supply hLeading. -/
theorem kx02_endpoint_of_leading (hLeading : DirichletShiftLeadingCoefficient)
    (hExtract : RelativeBandExtraction) : KX02 :=
  hExtract hLeading

end NumberTheory.FrontdoorSpecialisation2.Kings
