import FRONTDOOR_SPECIALISATION_1.WX_FIXED_PRIME_SCALING.Input_uncompiled
import FRONTDOOR_SPECIALISATION_1.WX_FIXED_PRIME_SCALING.supplication_01.Truncation_uncompiled
import FRONTDOOR_SPECIALISATION_1.WX_FIXED_PRIME_SCALING.supplication_02.RankLower_uncompiled
import FRONTDOOR_SPECIALISATION_1.WX_FIXED_PRIME_SCALING.supplication_03.DimensionLimit_uncompiled

/-!
WX03 main-endpoints: assemble the public dependent record from the numbered supplications.

Moved from the existing derived bridge without changing its proof bodies
or declaration names. Prepared source; not Lean-verified.
-/

noncomputable section

open Filter
open scoped Topology

namespace NumberTheory.FrontdoorSpecialisation1

/-- WX03 is a derived consequence of the quantitative rank lower bound
already present in WX02. No additional prime-distribution input is used. -/
noncomputable def wxFixedPrimeScaling_of_kreinRank
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1) :
    WX_FIXED_PRIME_SCALING P W1 W2 where
  truncation := fixedPrimeTruncation P W1 W2
  truncation_pos := fixedPrimeTruncation_pos P W1 W2
  truncation_tendsto := fixedPrimeTruncation_tendsto P W1 W2
  dimension_pos := fixedPrimeDimension_pos P W1 W2
  dimension_tendsto := fixedPrimeDimension_tendsto P W1 W2

end NumberTheory.FrontdoorSpecialisation1
