import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_03.DigitBounds_uncompiled

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

open NumberTheory.Frontdoor

/-- New growth obligation, stated as eventual smallness with all constants explicit. -/
def MaximalDigitGrowth : Prop :=
  ∀ (b N : ℕ), 2 ≤ b → 1 ≤ N → ∀ ε : ℝ, 0 < ε →
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      variableTerm b (alphabet b 1) j * (N : ℝ)^(2 * (j + 1)) < ε

end NumberTheory.FrontdoorSpecialisation2.Kings
