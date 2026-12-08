import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX03_WX04.Supplication_03_DimensionLimit_uncompiled

/-!
WX03 supplication_04: explicit truncation for the concrete WX01 residue map.
The source-dimension premise is inherited from WX02. Use the actual rank
bound p instead of the padded row count 2*p^2. No new research assumption.
Prepared source; not native-verified.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace NumberTheory.FrontdoorSpecialisation1

/-- The concrete route starts above the linear-in-p half-density threshold.
The stored index is h; the polynomial cutoff is K = 7*h. -/
def constructedPrimeTruncation (P : PrimeFamily)
    (p : PrimeIndex P) (n : ℕ) : ℕ :=
  2 * p.val + n + 2

theorem constructedPrimeTruncation_pos (P : PrimeFamily)
    (p : PrimeIndex P) (n : ℕ) :
    0 < constructedPrimeTruncation P p n := by
  unfold constructedPrimeTruncation
  omega

theorem constructedPrimeTruncation_tendsto (P : PrimeFamily)
    (p : PrimeIndex P) :
    Tendsto (constructedPrimeTruncation P p) atTop atTop := by
  have hs : StrictMono (constructedPrimeTruncation P p) := by
    intro i j hij
    unfold constructedPrimeTruncation
    omega
  exact hs.tendsto_atTop

/-- Preserve the actual finite rank loss, not merely a density margin. -/
theorem constructedPrimeDimension_rank_loss
    (P : PrimeFamily)
    (W2 : WX_KREIN_PADIC_INTERSECTION P (WX01.constructed P))
    (p : PrimeIndex P) (n : ℕ) :
    constructedPrimeTruncation P p n - p.val ≤
      W2.dimension p (constructedPrimeTruncation P p n) := by
  exact WX_KREIN_PADIC_INTERSECTION.constructed_intersection_lower_bound
    P p (constructedPrimeTruncation P p n)
    (W2.positive_dimension (constructedPrimeTruncation P p n))

theorem constructedPrimeDimension_linear_lower
    (P : PrimeFamily)
    (W2 : WX_KREIN_PADIC_INTERSECTION P (WX01.constructed P))
    (p : PrimeIndex P) (n : ℕ) :
    p.val + n + 2 ≤ W2.dimension p (constructedPrimeTruncation P p n) := by
  have h := constructedPrimeDimension_rank_loss P W2 p n
  unfold constructedPrimeTruncation at h ⊢
  omega

theorem constructedPrimeDimension_pos
    (P : PrimeFamily)
    (W2 : WX_KREIN_PADIC_INTERSECTION P (WX01.constructed P))
    (p : PrimeIndex P) (n : ℕ) :
    0 < W2.dimension p (constructedPrimeTruncation P p n) := by
  have h := constructedPrimeDimension_linear_lower P W2 p n
  omega

theorem constructedPrimeDimension_tendsto
    (P : PrimeFamily)
    (W2 : WX_KREIN_PADIC_INTERSECTION P (WX01.constructed P))
    (p : PrimeIndex P) :
    Tendsto (fun n => W2.dimension p (constructedPrimeTruncation P p n))
      atTop atTop := by
  refine Filter.tendsto_atTop.2 ?_
  intro N
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have h := constructedPrimeDimension_linear_lower P W2 p n
  omega

/-- A natural-number version of d >= K/14, avoiding division and coercions. -/
theorem constructedPrimeDimension_half_lower
    (P : PrimeFamily)
    (W2 : WX_KREIN_PADIC_INTERSECTION P (WX01.constructed P))
    (p : PrimeIndex P) (n : ℕ) :
    constructedPrimeTruncation P p n ≤
      2 * W2.dimension p (constructedPrimeTruncation P p n) := by
  have h := constructedPrimeDimension_linear_lower P W2 p n
  unfold constructedPrimeTruncation
  omega

end NumberTheory.FrontdoorSpecialisation1
