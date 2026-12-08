import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.«main-endpoints».Endpoint
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.CONDITIONAL_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.CONDITIONAL_SUB_PACKAGE_MAIN

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Coarse analytical isolation bridge; the detailed linear dominance and
Taylor remainder providers will discharge it later. -/
def KX03IsolationBridge : Prop := KX01Endpoint → KX02 → KX03

theorem kx03_endpoint_of_bridge (h₁ : KX01Endpoint) (h₂ : KX02)
    (hIso : KX03IsolationBridge) : KX03 :=
  hIso h₁ h₂

end NumberTheory.FrontdoorSpecialisation2.Kings
