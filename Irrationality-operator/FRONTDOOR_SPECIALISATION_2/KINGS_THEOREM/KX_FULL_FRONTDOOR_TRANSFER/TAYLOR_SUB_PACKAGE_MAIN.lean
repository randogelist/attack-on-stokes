import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.INTEGRATED_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.LINEAR_SUB_PACKAGE_MAIN

/-! Additive KX07 receiver. The integrated work request at c85d00d9
and the KX03 linear-provider work request at 47235053 are unchanged.
This source composes their candidate interfaces; it has no native work
receipt of its own. Taylor smallness remains an explicit proof argument. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- KX07 receives the exact KX03 Taylor-smallness contract. The relative
linear provider is supplied by the existing KX01/KX02 source interfaces.
No new independent mathematical condition is introduced. -/
theorem kx07_from_taylor
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hTaylor : PolynomialTaylorSmall) :
    KINGS_THEOREM_TARGET K :=
  kx07_from_isolation_bridge K
    (kx03_isolation_bridge_of_taylor hTaylor)

end NumberTheory.FrontdoorSpecialisation2.Kings
