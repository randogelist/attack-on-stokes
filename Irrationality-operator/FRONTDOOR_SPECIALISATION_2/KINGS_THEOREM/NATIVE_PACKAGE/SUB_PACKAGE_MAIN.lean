import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.SUB_PACKAGE_MAIN

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Explicit residual input packet. The KX node outputs are not hypotheses:
they are constructed below in topological order. -/
theorem KINGS_THEOREM_CONDITIONAL_CLOSURE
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
    KINGS_THEOREM_TARGET K := by
  have h₁ : KX01 := kx01_of_growth hGrowth
  have h₂ : KX02 := kx02_of_band_extraction hBand
  have h₃ : KX03 := kx03_of_nodes h₁ h₂ hLinear hTaylor
  have h₄ : KX04 := kx04_of_isolation_and_descent h₃ hDescent
  have h₅ : KX05 K := kx05_of_nodes K h₁ h₄
  have h₆ : KX06 K := kx06_of_cardinal_bounds K hIndex hLower hUpper
  exact kx07_of_nodes K hFrontdoor h₁ h₅ h₆

end NumberTheory.FrontdoorSpecialisation2.Kings
