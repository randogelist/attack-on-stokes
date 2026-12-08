import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.supplication_01.RootReceiver_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.supplication_02.SurvivorGeometry_uncompiled

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Exact capstone; the full FRONTDOOR theorem is still an explicit input. -/
theorem kx07_of_nodes (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hFrontdoor : ∀ b : ℕ, 2 ≤ b → NumberTheory.Frontdoor.Statement b)
    (h₁ : KX01) (h₅ : KX05 K) (h₆ : KX06 K) : KINGS_THEOREM_TARGET K :=
  KINGS_THEOREM_of_providers K hFrontdoor h₁.summability h₅ h₆

/-- Geometry companion: the very same exceptional set can retain survivor geometry,
when the countable-removal lemma is supplied. -/
theorem kx07_with_geometry (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hFrontdoor : ∀ b : ℕ, 2 ≤ b → NumberTheory.Frontdoor.Statement b)
    (h₅ : KX05 K) (h₆ : KX06 K) (hGeom : CountableRemovalGeometry) :
    ∀ b : ℕ, 2 ≤ b → ∃ E : Set ℝ,
      E.Countable ∧ E ⊆ NumberTheory.Frontdoor.H b 1 ∧ SurvivorGeometry b E ∧
      ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ c : FrontdoorCode b σ,
        NumberTheory.Frontdoor.value b c.val ∉ E →
          Algebra.trdeg K (↥(generatedField K b σ c)) = Cardinal.aleph0 := by
  intro b hb
  obtain ⟨E, hE, hsub, hgood⟩ := h₅ b hb
  refine ⟨E, hE, hsub, hGeom b hb (hFrontdoor b hb) E hE hsub, ?_⟩
  intro σ hs ht c hc
  exact h₆ b σ c (hgood σ hs ht c hc)

end NumberTheory.FrontdoorSpecialisation2.Kings
