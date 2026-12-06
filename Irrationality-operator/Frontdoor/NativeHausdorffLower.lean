import Frontdoor.FrostmanMeasureEdge
import Frontdoor.NativeCodingMeasure

/-!
# FRONTDOOR: positive critical Hausdorff measure for the actual family

The uniform coding measure has full mass on `H b s` and satisfies the
finite-prefix interval-grid bound. The adjacent-scale mass-distribution
argument therefore gives positive critical measure. Combined with the
native finite-cover upper bound, this proves both strict inequalities
without either project research axiom.

These are source proofs; native work-check evidence is recorded separately.
-/

noncomputable section

namespace NumberTheory.Frontdoor

theorem native_hausdorffMeasure_positive
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    0 < MeasureTheory.Measure.hausdorffMeasure s (H b s) := by
  exact hausdorffMeasure_pos_of_intervalGridBound b hb s hs ht
    (codingMeasure b hb s) (codingMeasure_H b hb s)
    (codingMeasure_grid_bound b hb s hs.le ht.le)

theorem native_hausdorffMeasure_critical
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    0 < MeasureTheory.Measure.hausdorffMeasure s (H b s) ∧
      MeasureTheory.Measure.hausdorffMeasure s (H b s) < ⊤ := by
  exact ⟨native_hausdorffMeasure_positive b hb s hs ht,
    native_hausdorffMeasure_finite b hb s hs ht⟩

end NumberTheory.Frontdoor
