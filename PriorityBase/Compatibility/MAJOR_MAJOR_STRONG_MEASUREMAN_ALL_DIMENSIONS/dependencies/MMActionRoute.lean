import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.MMObjects
import StrongMeasuremanFiniteSections

/-! B-Tier candidate · stage 4 · nodes 12–15 · uncompiled.
m labels the tests needed to detect finite lifespan. For the T³ strict QFB
shortcut the same datum-dependent test may be repeated for every m.
This branch is independent of the window modules.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
set_option autoImplicit false

namespace StrongMeasureman.AllDimensions

variable {D : Type} [MeasurableSpace D] (μ : Measure D) (M : Model D)

/-- The physical criterion, escape, tightness and original-trace lift are inputs. -/
def ActionRoute : Prop :=
  ∃ B : ℕ → ℕ → D → ℝ≥0∞,
    (∀ m n, Measurable (B m n)) ∧
    M.regularᶜ ⊆ (⋃ m, {a | (⨆ n, B m n a) = ∞}) ∧
    (∀ m a, (⨆ n, B m n a) = ∞ → Tendsto (fun n => B m n a) atTop (𝓝 ∞)) ∧
    (∀ m, ∃ φ : ℕ → ℕ, StrictMono φ ∧ tightAlong μ (B m) φ) ∧
    μ (M.regular \ M.admitted) = 0

theorem frontier_of_actions [IsProbabilityMeasure μ]
    (hA : MeasurableSet M.admitted) (hs : M.admitted ⊆ M.regular)
    (h : ActionRoute μ M) : FrontierAt μ M := by
  obtain ⟨B, hB, hbreak, hescape, htight, hlift⟩ := h
  have hz (m : ℕ) : μ {a | (⨆ n, B m n a) = ∞} = 0 :=
    (infiniteBudget_null_iff_exists_tight_subsequence μ (B m) (hB m)
      (hescape m)).mpr (htight m)
  have hb : μ M.regularᶜ = 0 :=
    measure_mono_null hbreak (measure_iUnion_null hz)
  have hdiff : μ ((univ : Set D) \ M.regular) = 0 := by
    have heq : (univ : Set D) \ M.regular = M.regularᶜ := by
      ext a
      simp
    rw [heq]
    exact hb
  have hreg : μ M.regular = 1 := full_of_null_gap μ measure_univ hdiff
  exact ⟨hA, hs, full_of_null_gap μ hreg hlift⟩

end StrongMeasureman.AllDimensions
