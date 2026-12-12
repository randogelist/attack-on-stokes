import KTheta6N.Spine.KThetaH1ConcavityArithmetic

/-!
Arithmetic edge for the proposed H1 potential-concavity argument.

UNCOMPILED CANDIDATE. This file proves neither a second-derivative identity
nor the global potential cap. It has not been run through Lean or audited.
The full proof still requires matching these expressions to the actual
arcsine potential and its derivatives.
-/

namespace KTheta.H1ArcCurvature
noncomputable section
open scoped BigOperators

/-- For an active arc, its positive curvature term is at least the
corresponding inverse-square term. -/
theorem inverse_square_le_arc_term (t r : ℝ)
    (ht : 0 < t) (hr : 0 ≤ r) (hrt : r < t) :
    1 / t^2 ≤ t / ((t^2-r^2) * Real.sqrt (t^2-r^2)) := by
  have hdiff : 0 < t^2-r^2 := by
    have hprod : 0 < (t-r)*(t+r) := mul_pos (by linarith) (by linarith)
    nlinarith only [hprod]
  have hspos : 0 < Real.sqrt (t^2-r^2) := Real.sqrt_pos.2 hdiff
  have hsle : Real.sqrt (t^2-r^2) ≤ t := by
    calc
      Real.sqrt (t^2-r^2) ≤ Real.sqrt (t^2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
      _ = t := by rw [Real.sqrt_sq_eq_abs, abs_of_pos ht]
  have hprod : (t^2-r^2) * Real.sqrt (t^2-r^2) ≤ t^2*t := by
    calc
      (t^2-r^2) * Real.sqrt (t^2-r^2) ≤
          t^2 * Real.sqrt (t^2-r^2) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg r]) hspos.le
      _ ≤ t^2*t := mul_le_mul_of_nonneg_left hsle (sq_nonneg t)
  have hden : 0 < (t^2-r^2) * Real.sqrt (t^2-r^2) := mul_pos hdiff hspos
  apply (div_le_div_iff₀ (sq_pos_of_pos ht) hden).2
  nlinarith only [hprod]

set_option maxRecDepth 4096 in
/-- The frozen radii all lie below 1. -/
theorem comparisonRadius_lt_one (j : Fin 10) :
    MoEnergyAmend.comparisonRadius j < 1 := by
  fin_cases j <;> norm_num [MoEnergyAmend.comparisonRadius, Frontier.Arch.radii]

/-- In the large-t region all frozen arcs are active and their weighted
curvature sum has the lower bound required by the arithmetic concavity
spine. This is not a derivative statement. -/
theorem weighted_arc_curvature_large (t : ℝ) (ht : 0 < t)
    (hlarge : (13/8 : ℝ) ≤ t^2) :
    (3/4 : ℝ) / t^2 ≤
      ∑ j : Fin 10, MoEnergyAmend.comparisonMass j *
        (t / ((t^2-(MoEnergyAmend.comparisonRadius j)^2) *
          Real.sqrt (t^2-(MoEnergyAmend.comparisonRadius j)^2))) := by
  have ht1 : (1 : ℝ) < t := by nlinarith
  apply H1ConcavityArithmetic.weighted_arc_curvature_lower
  intro j
  have hrpos := (H1TrialConstant.comparison_data_nonnegative j).2
  have hrlt : MoEnergyAmend.comparisonRadius j < t :=
    lt_trans (comparisonRadius_lt_one j) ht1
  exact inverse_square_le_arc_term t _ ht hrpos.le hrlt

end
end KTheta.H1ArcCurvature
