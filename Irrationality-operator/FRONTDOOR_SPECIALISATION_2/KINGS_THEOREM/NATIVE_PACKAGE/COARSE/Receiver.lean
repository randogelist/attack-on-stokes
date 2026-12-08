import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.COARSE.Conditions

/-! Coarse conditional construction. All unresolved mathematics is explicit.
No native work pass is claimed by this source. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- Minimal KX07 receiving theorem from the four broad provider contracts.
This module is independent of every detailed KX proof module. -/
theorem KINGS_THEOREM_coarse_of_uniform
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hParent : CoarseParentFrontdoor)
    (hSum : FullRangeSummability)
    (hAI : UniformAlgebraicIndependence K)
    (hTrdeg : TrdegTransfer K) :
    KINGS_THEOREM_TARGET K := by
  intro b hb
  obtain ⟨E, hE, hsub, hgood⟩ := hAI b hb
  refine ⟨hParent b hb, E, hE, hsub, ?_⟩
  intro σ hs ht
  refine ⟨hSum b σ hb hs ht, ?_⟩
  intro c hc
  exact hTrdeg b σ c (hgood σ hs ht c hc)

end NumberTheory.FrontdoorSpecialisation2.Kings
