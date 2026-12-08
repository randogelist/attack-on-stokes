import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.«main-endpoints».Endpoint_uncompiled

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Two-sided scaled band, sufficient for relative tail dominance.
The factor 3 is the ratio of upper and lower bounds. -/
def RelativeShiftBand : Prop :=
  ∀ g : DirichletLIndex →₀ ℂ, g ≠ 0 →
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a : ℝ, 0 < a ∧
      ∃ J : ℕ, ∀ r : ℕ, J ≤ r →
        a ≤ (N : ℝ)^(2*r) * ‖relationShift g r‖ ∧
        (N : ℝ)^(2*r) * ‖relationShift g r‖ ≤ 3*a

/-- New elementary bridge from the actual quantitative AX03 endpoint. -/
def RelativeBandExtraction : Prop :=
  DirichletShiftLeadingCoefficient → RelativeShiftBand

abbrev KX02 : Prop := RelativeShiftBand

end NumberTheory.FrontdoorSpecialisation2.Kings
