import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.ReducedAssembly_uncompiled

/-! Prepared theorem-backed provider; native elaboration is pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Exact same frozen target, reduced residual provider surface. -/
theorem KINGS_THEOREM_reduced
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hFrontdoor : ∀ b : ℕ, 2 ≤ b → NumberTheory.Frontdoor.Statement b)
    (hLinear : LinearDominanceFromBounds)
    (hTaylor : TaylorSmallFromGrowth)
    (hDescent : DerivativeDescent) :
    KINGS_THEOREM_TARGET K :=
  KINGS_THEOREM_CONDITIONAL_REDUCED K hFrontdoor hLinear hTaylor hDescent

end NumberTheory.FrontdoorSpecialisation2.Kings
