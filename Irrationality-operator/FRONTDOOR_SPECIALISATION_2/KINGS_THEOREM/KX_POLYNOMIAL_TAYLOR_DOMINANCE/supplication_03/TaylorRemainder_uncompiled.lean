import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_01.PolynomialCore_uncompiled

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Polynomial Taylor remainder at one fixed code.
The scale is the same explicit digit/Dirichlet scale as the linear lower bound. -/
def PolynomialTaylorSmall : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (P : ComplexPolynomial) (c : FullCode b)
    (N : ℕ), 1 ≤ N → ∀ a : ℝ, 0 < a →
      ∃ J : ℕ, ∀ (j : ℕ) (d : FullCode b), J ≤ j →
        firstDifference j c d →
        ‖polynomialReadout P d - polynomialReadout P c -
          linearDelta (polynomialGradient P c) c d‖ <
          dominanceScale a N j c d

def TaylorSmallFromGrowth : Prop := KX01 → PolynomialTaylorSmall

end NumberTheory.FrontdoorSpecialisation2.Kings
