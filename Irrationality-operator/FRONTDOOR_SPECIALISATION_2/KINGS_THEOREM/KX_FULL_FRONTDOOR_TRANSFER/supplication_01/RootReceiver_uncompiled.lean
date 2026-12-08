import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.SUB_PACKAGE_MAIN

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Compatibility receiver: exact frozen target, no change to the proposition. -/
theorem KINGS_THEOREM_of_providers
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hFrontdoor : ∀ b : ℕ, 2 ≤ b → NumberTheory.Frontdoor.Statement b)
    (hSum : FullRangeSummability)
    (hAI : UniformAlgebraicIndependence K)
    (hTrdeg : TrdegTransfer K) :
    KINGS_THEOREM_TARGET K := by
  intro b hb
  obtain ⟨E, hE, hsub, hgood⟩ := hAI b hb
  refine ⟨hFrontdoor b hb, E, hE, hsub, ?_⟩
  intro σ hs ht
  refine ⟨hSum b σ hb hs ht, ?_⟩
  intro c hc
  exact hTrdeg b σ c (hgood σ hs ht c hc)

end NumberTheory.FrontdoorSpecialisation2.Kings
