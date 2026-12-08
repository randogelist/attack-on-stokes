import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS07_UNIVERSAL_ROOT_ASSEMBLY.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS03_MULTIBLOCK_POLYNOMIAL_NOWHERE_DENSE.NATIVE_SUB_PACKAGE_MAIN

/-! Royal Court CS03. Prepared theorem source; no new native evidence. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
universe u

/-- The multiblock provider is supplied by the actual CS03 proof term.
The two CS04 contracts remain explicit, with no change to the frozen root. -/
theorem KINGS_CARDINAL_SPECTRUM_THEOREM_of_perfect_providers
    (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (hAnalytic : CS04AnalyticCantor) (hFusion : CS04PerfectFusion K) :
    KINGS_CARDINAL_SPECTRUM_TARGET K :=
  KINGS_CARDINAL_SPECTRUM_THEOREM_of_providers K
    (cs03_emptyInterior_native K) hAnalytic hFusion

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
