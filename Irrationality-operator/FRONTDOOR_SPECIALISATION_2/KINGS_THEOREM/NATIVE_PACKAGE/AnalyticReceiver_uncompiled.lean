import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.Reduced_Target_Theorem
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.«main-endpoints».NativeProvider_uncompiled

/-! Prepared source candidate; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Same frozen KINGS target, with only the two KX03 bridge inputs
and the parent FRONTDOOR statement explicitly assumed. -/
theorem KINGS_THEOREM_analytic_reduced
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hFrontdoor : ∀ b : ℕ, 2 ≤ b → NumberTheory.Frontdoor.Statement b)
    (hLinear : LinearDominanceFromBounds)
    (hTaylor : TaylorSmallFromGrowth) :
    KINGS_THEOREM_TARGET K :=
  KINGS_THEOREM_reduced K hFrontdoor hLinear hTaylor
    kx04_derivative_descent_candidate

end NumberTheory.FrontdoorSpecialisation2.Kings
