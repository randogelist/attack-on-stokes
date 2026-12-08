import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_KREIN_PADIC_INTERSECTION_uncompiled

/-! WX03 contract: truncation stores the h-index; the paper degree cutoff is K = 7*h. -/
noncomputable section
open Filter
open scoped Topology
namespace NumberTheory.FrontdoorSpecialisation1

structure WX_FIXED_PRIME_SCALING (P : PrimeFamily)
    (W1 : WX_PADIC_RESIDUE_MAP P) (W2 : WX_KREIN_PADIC_INTERSECTION P W1) where
  truncation : PrimeIndex P → ℕ → ℕ
  truncation_pos : ∀ p n, 0 < truncation p n
  truncation_tendsto : ∀ p, Tendsto (truncation p) atTop atTop
  dimension_pos : ∀ p n, 0 < W2.dimension p (truncation p n)
  dimension_tendsto : ∀ p,
    Tendsto (fun n => W2.dimension p (truncation p n)) atTop atTop

end NumberTheory.FrontdoorSpecialisation1
