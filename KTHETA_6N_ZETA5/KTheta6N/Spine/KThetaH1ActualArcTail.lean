import KTheta6N.Spine.KThetaH1ActualPotential
import KTheta6N.Spine.KThetaH1MoArcsineAtoms
import KTheta6N.Spine.KThetaH1ArcCurvature
import KTheta6N.Spine.KThetaH1TailWeightedCandidate

/-!
Candidate tail bound for the actual ten KTheta arc potentials.

UNCOMPILED: no Lean run or axiom audit has occurred. This proves neither
the tail field-integral inequalities, the global cap nor H1. The imported
circle/arcsine ports and Mathlib APIs need external Lean 4.33.0 checking.
-/

open MeasureTheory intervalIntegral
open scoped BigOperators

namespace KTheta.H1ActualArcTail
noncomputable section

/-- Each actual comparison arc is supported in [0,1]. -/
theorem arc_point_bounds (j : Fin 10) (θ : ℝ) :
    0 ≤ (MoEnergyAmend.comparisonRadius j)^2 / 2 * (1 + Real.cos θ) ∧
    (MoEnergyAmend.comparisonRadius j)^2 / 2 * (1 + Real.cos θ) ≤ 1 := by
  let r := MoEnergyAmend.comparisonRadius j
  have hr0 : 0 < r := FirstEnergy.comparisonRadius_pos j
  have hr1 : r < 1 := H1ArcCurvature.comparisonRadius_lt_one j
  have hr2 : r^2 ≤ 1 := by nlinarith
  have hc0 : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  have hc2 : 1 + Real.cos θ ≤ 2 := by linarith [Real.cos_le_one θ]
  have hmul : 0 ≤ r^2 * (2-(1+Real.cos θ)) :=
    mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hc2)
  change 0 ≤ r^2 / 2 * (1 + Real.cos θ) ∧
    r^2 / 2 * (1 + Real.cos θ) ≤ 1
  constructor
  · positivity
  · nlinarith only [hr2, hmul]

/-- At a point to the right of the support, each normalized frozen arc
potential is bounded above by the logarithm of that point. -/
theorem arcPotential_le_two_log (j : Fin 10) (t : ℝ) (ht : 2 ≤ t) :
    H1ActualPotential.arcPotential j (t^2) ≤ 2 * Real.log t := by
  let r := MoEnergyAmend.comparisonRadius j
  let a : ℝ → ℝ := fun θ => r^2 / 2 * (1 + Real.cos θ)
  have hr : 0 < r := FirstEnergy.comparisonRadius_pos j
  have hd : 0 < r^2 / 2 := by positivity
  have hcurve (θ : ℝ) :
      H1MoArcsinePort.arcCurve (r^2/2) (r^2/2) θ = (a θ : ℂ) := by
    unfold H1MoArcsinePort.arcCurve a
    congr 1
    ring
  have hint := H1MoArcsinePort.arc_log_integrable (z := ((t^2 : ℝ) : ℂ))
    (m := r^2/2) (r := r^2/2) hd
  simp_rw [hcurve] at hint
  have hpt (θ : ℝ) :
      Real.log ‖((t^2 : ℝ) : ℂ) - (a θ : ℂ)‖ ≤ 2*Real.log t := by
    have ha : 0 ≤ a θ ∧ a θ ≤ 1 := by
      simpa only [a, r] using arc_point_bounds j θ
    have hpos : 0 < t^2-a θ := by nlinarith
    have hnorm : ‖((t^2 : ℝ) : ℂ) - (a θ : ℂ)‖ = t^2-a θ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpos]
    rw [hnorm]
    have hlog : Real.log (t^2-a θ) ≤ Real.log (t^2) :=
      Real.log_le_log hpos (by linarith [ha.1])
    have hlogpow : Real.log (t^2) = 2*Real.log t := by
      rw [Real.log_pow] <;> norm_num
    linarith
  have hint_le :
      (∫ θ in (0:ℝ)..2*Real.pi,
        Real.log ‖((t^2 : ℝ) : ℂ) - (a θ : ℂ)‖) ≤
      (2*Real.pi) * (2*Real.log t) := by
    calc
      (∫ θ in (0:ℝ)..2*Real.pi,
          Real.log ‖((t^2 : ℝ) : ℂ) - (a θ : ℂ)‖) ≤
          ∫ _θ in (0:ℝ)..2*Real.pi, (2*Real.log t) := by
        apply intervalIntegral.integral_mono_on (by positivity) hint
          intervalIntegrable_const
        intro θ hθ
        exact hpt θ
      _ = (2*Real.pi) * (2*Real.log t) := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : (0:ℝ) < 2*Real.pi := by positivity
  unfold H1ActualPotential.arcPotential
  change (2*Real.pi)⁻¹ *
      (∫ θ in (0:ℝ)..2*Real.pi,
        Real.log ‖((t^2 : ℝ) : ℂ) - (a θ : ℂ)‖) ≤ 2*Real.log t
  calc
    (2*Real.pi)⁻¹ *
        (∫ θ in (0:ℝ)..2*Real.pi,
          Real.log ‖((t^2 : ℝ) : ℂ) - (a θ : ℂ)‖) ≤
        (2*Real.pi)⁻¹ * ((2*Real.pi) * (2*Real.log t)) :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpi.le)
    _ = 2*Real.log t := by field_simp [ne_of_gt hpi]

/-- The actual weighted comparison potential obeys the tail bound. -/
theorem comparisonPotential_le (t : ℝ) (ht : 2 ≤ t) :
    2 * H1ActualPotential.comparisonPotential (t^2) ≤ 3 * Real.log t := by
  have h := H1TailWeightedCandidate.weighted_upper_of_arc_bounds
    H1ActualPotential.arcPotential t (fun j => arcPotential_le_two_log j t ht)
  simpa only [H1ActualPotential.comparisonPotential,
    H1TailWeightedCandidate.weightedPotential] using h

/-- Actual-potential tail majorant, conditional only on the two stated
field-integral estimates. Their verification remains separate. -/
theorem totalPotential_le_of_field_bounds (t : ℝ) (ht : 2 ≤ t)
    (hsmall : (∫ s in (0:ℝ)..(1/8), Real.log (t^2+s^2)) ≤
      (1/4:ℝ) * Real.log t + 1 / (1536 * t^2))
    (hlarge : 2 * Real.log t ≤
      (∫ s in (0:ℝ)..1, Real.log (t^2+s^2))) :
    H1CircleAssembly.TotalPotential H1ActualPotential.comparisonPotential t ≤
      -(2 * Real.pi * t) + (9/4:ℝ) * Real.log t + 5/(1536*t^2) := by
  have h := H1TailWeightedCandidate.total_tail_of_arc_and_field_bounds
    H1ActualPotential.arcPotential t (fun j => arcPotential_le_two_log j t ht)
    hsmall hlarge
  simpa only [H1CircleAssembly.TotalPotential,
    H1ActualPotential.comparisonPotential,
    H1TailWeightedCandidate.weightedPotential] using h

end
end KTheta.H1ActualArcTail
