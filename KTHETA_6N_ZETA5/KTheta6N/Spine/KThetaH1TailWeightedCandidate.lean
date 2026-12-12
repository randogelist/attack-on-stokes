import KTheta6N.Spine.KThetaH1FieldTailCandidate
import KTheta6N.Spine.KThetaH1TrialConstant

/-!
Internal candidate, not compiled or audited. This finite weighted transfer
does not establish the actual arc integrals, field integral inequalities, or
the global H1 hypothesis. All such semantic inputs are explicit.
-/

namespace KTheta.H1TailWeightedCandidate
noncomputable section
open MeasureTheory
open scoped BigOperators

def weightedPotential (u : Fin 10 → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ j : Fin 10, MoEnergyAmend.comparisonMass j * u j s

/-- If each normalized frozen arc potential is bounded by its pointwise
support bound, total comparison potential is bounded using total mass 3/4. -/
theorem weighted_upper_of_arc_bounds (u : Fin 10 → ℝ → ℝ) (t : ℝ)
    (hu : ∀ j, u j (t^2) ≤ 2 * Real.log t) :
    2 * weightedPotential u (t^2) ≤ 3 * Real.log t := by
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 10))) =>
    mul_le_mul_of_nonneg_left (hu j)
      (H1TrialConstant.comparison_data_nonnegative j).1)
  have hr : (∑ j : Fin 10, MoEnergyAmend.comparisonMass j * (2 * Real.log t)) =
      (3/4 : ℝ) * (2 * Real.log t) := by
    rw [← Finset.sum_mul, MoEnergyAmend.comparisonMass_sum]
  rw [hr] at hsum
  dsimp only [weightedPotential]
  linarith

/-- Conditional frozen tail estimate. `hu`, `hsmall`, and `hlarge` must be
proved for actual normalized arc and logarithmic field integrals. -/
theorem total_tail_of_arc_and_field_bounds (u : Fin 10 → ℝ → ℝ) (t : ℝ)
    (hu : ∀ j, u j (t^2) ≤ 2 * Real.log t)
    (hsmall : (∫ s in (0:ℝ)..(1/8), Real.log (t^2+s^2)) ≤
      (1/4:ℝ) * Real.log t + 1 / (1536 * t^2))
    (hlarge : 2 * Real.log t ≤
      (∫ s in (0:ℝ)..1, Real.log (t^2+s^2))) :
    2 * weightedPotential u (t^2) + Stage3.Arch.compactField t ≤
      -(2 * Real.pi * t) + (9/4:ℝ) * Real.log t + 5/(1536*t^2) := by
  have hU := weighted_upper_of_arc_bounds u t hu
  have hF := H1FieldTailCandidate.compactField_le_of_integral_estimates t hsmall hlarge
  linarith

end
end KTheta.H1TailWeightedCandidate
