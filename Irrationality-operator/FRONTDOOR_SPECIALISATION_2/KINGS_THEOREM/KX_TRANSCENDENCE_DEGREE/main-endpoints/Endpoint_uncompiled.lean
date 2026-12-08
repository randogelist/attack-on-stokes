import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.«main-endpoints».Endpoint
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.supplication_01.TrdegLower_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.supplication_02.TrdegUpper_uncompiled

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

theorem kx06_of_cardinal_bounds (K : Type*) [Field K] [Algebra K ℂ]
    (hIndex : DirichletIndexCardinality) (hLower : IndependentFamilyLowerBound K)
    (hUpper : GeneratedFieldUpperBound K) : KX06 K := by
  intro b σ c hAI
  have hl := hLower b σ c hAI
  rw [hIndex] at hl
  exact le_antisymm (hUpper b σ c) hl

end NumberTheory.FrontdoorSpecialisation2.Kings
