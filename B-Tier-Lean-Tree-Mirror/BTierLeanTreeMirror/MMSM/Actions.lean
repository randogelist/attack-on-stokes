import BTierLeanTreeMirror.MMSM.Core

/-!
# Fixed-law action route

The analytical cutoff estimates are providers.  The live MMSM spine consumes
only their two conclusions: physical failure is null and the regular trace gap
is null under the same fixed law.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u

/-- Minimal conclusion of the physical-action branch. -/
structure ActionRoute {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (M : Model D) : Prop where
  physicalFailureNull : μ M.regularᶜ = 0
  representationGapNull : μ (M.regular \ M.admitted) = 0

/-- Convert cutoff-event nullity into the minimal action-route contract. -/
theorem actionRoute_of_cutoffs {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (M : Model D)
    (B : Nat → Nat → D → ℝ≥0∞)
    (hbreak : M.regularᶜ ⊆ (⋃ m, {a | (⨆ n, B m n a) = ∞}))
    (hnull : ∀ m, μ {a | (⨆ n, B m n a) = ∞} = 0)
    (hlift : μ (M.regular \ M.admitted) = 0) :
    ActionRoute μ M :=
  ⟨measure_mono_null hbreak (measure_iUnion_null hnull), hlift⟩

/-- Close one MMSM cell through physical failure and regular-trace nullity. -/
theorem frontier_of_actions {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model D)
    (hA : MeasurableSet M.admitted)
    (hs : M.admitted ⊆ M.regular)
    (h : ActionRoute μ M) : FrontierAt μ M := by
  have hdiff : μ ((Set.univ : Set D) \ M.regular) = 0 := by
    have heq : (Set.univ : Set D) \ M.regular = M.regularᶜ := by
      ext a
      simp
    rw [heq]
    exact h.physicalFailureNull
  have hreg : μ M.regular = 1 :=
    full_of_null_gap μ measure_univ hdiff
  exact ⟨hA, hs, full_of_null_gap μ hreg h.representationGapNull⟩

end BTierLeanTreeMirror.MMSM
