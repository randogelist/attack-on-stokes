import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.INTEGRATED_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.NATIVE_SUB_PACKAGE_MAIN

/-! Final KX07 assembly candidate over the existing seven-node architecture.

The integrated receiver consumes KX03IsolationBridge. The new KX03
native provider supplies that exact bridge using its own upstream
contracts and local analytical construction.

This is prepared source, not a native work pass or final certification.
Historical conditional entrypoints and evidence remain unchanged.
-/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- Full frozen KINGS target, with no explicit research hypothesis.
The countable field and its complex algebra structure are the original
target's ambient assumptions, not additional analytical conditions. -/
theorem KINGS_THEOREM_unconditional_candidate
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K] :
    KINGS_THEOREM_TARGET K :=
  kx07_from_isolation_bridge K kx03_native

end NumberTheory.FrontdoorSpecialisation2.Kings
