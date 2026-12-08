import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.«main-endpoints».Endpoint

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

def KX04 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ P : ComplexPolynomial, P ≠ 0 →
    (zeroFiber b P).Countable

end NumberTheory.FrontdoorSpecialisation2.Kings
