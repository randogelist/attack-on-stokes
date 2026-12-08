import FRONTDOOR_SPECIALISATION_1.WX_KREIN_PADIC_INTERSECTION.Derived_uncompiled

/-! WX03: growing dimensions for each fixed prime, not a moving-prime limit. -/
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
