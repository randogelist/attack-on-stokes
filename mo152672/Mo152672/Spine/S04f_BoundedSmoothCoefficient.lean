import Mo152672.Spine.S04e_LocalizedIntegrability

/-!
# S04f — bounded smooth coefficients belong to L-infinity on finite measure

This is the coefficient-side input needed to instantiate S04e with
derivatives of a smooth compactly supported cutoff.
-/

namespace OMA.S_mo_152672.Spine

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsFiniteMeasure μ]

/-- A continuous globally bounded scalar coefficient is in every Lp
space on a finite-measure space, in particular in L-infinity. -/
theorem continuous_memLp_top_of_bound
    {a : X → ℝ} (ha : Continuous a) (C : ℝ)
    (hbound : ∀ x, ‖a x‖ ≤ C) :
    MemLp a ∞ μ := by
  apply MemLp.of_bound ha.aestronglyMeasurable C
  exact Filter.Eventually.of_forall hbound

end OMA.S_mo_152672.Spine
