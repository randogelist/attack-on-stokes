import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.Core_uncompiled

/-! Conditional root assembly. KX02–KX04 are indexed prerequisites of
KX05; they are not yet theorem-backed supplies. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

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
