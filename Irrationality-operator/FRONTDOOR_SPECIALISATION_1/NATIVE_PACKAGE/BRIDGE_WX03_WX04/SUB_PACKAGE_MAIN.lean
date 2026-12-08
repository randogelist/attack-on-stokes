import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_FIXED_PRIME_SCALING_uncompiled
import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX03_WX04.Supplication_01_Truncation_uncompiled
import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX03_WX04.Supplication_02_RankLower_uncompiled
import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX03_WX04.Supplication_03_DimensionLimit_uncompiled
import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX03_WX04.Supplication_04_ConstructedResidue_uncompiled

/-!
WX03 main-endpoints: assemble the public dependent record from the numbered supplications.

The record constructor is unchanged. The quantitative rank readout is
exported on the same selected sequence. Prepared source; not Lean-verified.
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

/-- Quantitative lower bound for the actual degree along the exact WX03
record consumed by WX04. This is a readout of the derived record, not a
new premise or a separately chosen truncation sequence. -/
theorem wxFixedPrimeScaling_rank_lower
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) (n : ℕ) :
    W2.kappa p *
        ((7 * (wxFixedPrimeScaling_of_kreinRank P W1 W2).truncation p n : ℕ) : ℝ) ≤
      (W2.dimension p ((wxFixedPrimeScaling_of_kreinRank P W1 W2).truncation p n) : ℝ) := by
  exact fixedPrimeRankLower_at_truncation P W1 W2 p n

/-- Concrete WX01 route. The input is the same WX02 record on the actual
constructed residue map. No row-density equality is required. -/
noncomputable def wxFixedPrimeScaling_of_constructedResidue
    (P : PrimeFamily)
    (W2 : WX_KREIN_PADIC_INTERSECTION P (WX01.constructed P)) :
    WX_FIXED_PRIME_SCALING P (WX01.constructed P) W2 where
  truncation := constructedPrimeTruncation P
  truncation_pos := constructedPrimeTruncation_pos P
  truncation_tendsto := constructedPrimeTruncation_tendsto P
  dimension_pos := constructedPrimeDimension_pos P W2
  dimension_tendsto := constructedPrimeDimension_tendsto P W2

/-- The selected concrete sequence retains the sharper rank-loss bound. -/
theorem wxFixedPrimeScaling_constructed_rank_loss
    (P : PrimeFamily)
    (W2 : WX_KREIN_PADIC_INTERSECTION P (WX01.constructed P))
    (p : PrimeIndex P) (n : ℕ) :
    (wxFixedPrimeScaling_of_constructedResidue P W2).truncation p n - p.val ≤
      W2.dimension p ((wxFixedPrimeScaling_of_constructedResidue P W2).truncation p n) := by
  exact constructedPrimeDimension_rank_loss P W2 p n

/-- The actual dimension exceeds p+n+2 at the same chosen index. -/
theorem wxFixedPrimeScaling_constructed_linear_lower
    (P : PrimeFamily)
    (W2 : WX_KREIN_PADIC_INTERSECTION P (WX01.constructed P))
    (p : PrimeIndex P) (n : ℕ) :
    p.val + n + 2 ≤
      W2.dimension p ((wxFixedPrimeScaling_of_constructedResidue P W2).truncation p n) := by
  exact constructedPrimeDimension_linear_lower P W2 p n

/-- The concrete branch supplies K <= 14*d directly to WX04. -/
theorem wxFixedPrimeScaling_constructed_degree_bound
    (P : PrimeFamily)
    (W2 : WX_KREIN_PADIC_INTERSECTION P (WX01.constructed P))
    (p : PrimeIndex P) (n : ℕ) :
    7 * (wxFixedPrimeScaling_of_constructedResidue P W2).truncation p n ≤
      14 * W2.dimension p
        ((wxFixedPrimeScaling_of_constructedResidue P W2).truncation p n) := by
  have h := constructedPrimeDimension_half_lower P W2 p n
  change 7 * constructedPrimeTruncation P p n ≤
    14 * W2.dimension p (constructedPrimeTruncation P p n)
  omega

end NumberTheory.FrontdoorSpecialisation1
