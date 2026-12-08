import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.SUB_PACKAGE_MAIN

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Main KINGS endpoint, assembled through seven conditional nodes.
All residual research inputs remain explicit proof arguments. -/
theorem KINGS_THEOREM
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hFrontdoor : ∀ b : ℕ, 2 ≤ b → NumberTheory.Frontdoor.Statement b)
    (hGrowth : MaximalDigitGrowth)
    (hBand : RelativeBandExtraction)
    (hLinear : LinearDominanceFromBounds)
    (hTaylor : TaylorSmallFromGrowth)
    (hDescent : DerivativeDescent)
    (hIndex : DirichletIndexCardinality)
    (hLower : IndependentFamilyLowerBound K)
    (hUpper : GeneratedFieldUpperBound K) :
    KINGS_THEOREM_TARGET K :=
  KINGS_THEOREM_CONDITIONAL_CLOSURE K hFrontdoor hGrowth hBand hLinear hTaylor hDescent hIndex hLower hUpper

end NumberTheory.FrontdoorSpecialisation2.Kings
