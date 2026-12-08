import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_01.PolynomialLocalCore

/-! KX03 scoped construction. Prepared source; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Uniform late first-difference lower bound for a fixed complex linear form.
This is the relative version of AX05/AX06, including the full alphabet. -/
def RelativeLinearSeparation : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ g : DirichletLIndex →₀ ℂ, g ≠ 0 →
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a : ℝ, 0 < a ∧
      ∃ J : ℕ, ∀ (j : ℕ) (c d : FullCode b), J ≤ j →
        firstDifference j c d →
        dominanceScale a N j c d ≤ ‖linearDelta g c d‖

end NumberTheory.FrontdoorSpecialisation2.Kings
