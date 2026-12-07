import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.MMWindowMass

/-! B-Tier candidate · stage 3 · node 09 · uncompiled.
Restriction, chart coverage and the realization gap have distinct premises.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace StrongMeasureman.AllDimensions

variable {D : Type} [MeasurableSpace D] (μ : Measure D) (M : Model D)

def WindowRoute : Prop :=
  ∃ (W : Windows.{0,0} D) (c : Cost W),
    (∀ m k, MeasurableSet (finiteTraces W c m k)) ∧
    M.admitted ⊆ (⋂ m, W.admitted m) ∧
    (∀ m, (⨆ k, μ (finiteTraces W c m k)) = 1) ∧
    μ ((⋂ m, W.admitted m) \ M.admitted) = 0

theorem frontier_of_windows [IsProbabilityMeasure μ]
    (hA : MeasurableSet M.admitted) (hs : M.admitted ⊆ M.regular)
    (h : WindowRoute μ M) : FrontierAt μ M := by
  obtain ⟨W, c, hS, _, hcover, hgap⟩ := h
  have hW : μ (⋂ m, W.admitted m) = 1 := by
    rw [window_mass μ W c hS]
    simp [hcover]
  exact ⟨hA, hs, full_of_null_gap μ hW hgap⟩

end StrongMeasureman.AllDimensions
