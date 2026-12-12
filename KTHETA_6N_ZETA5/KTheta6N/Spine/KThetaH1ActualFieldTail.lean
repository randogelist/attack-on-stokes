import KTheta6N.Spine.KThetaH1ActualArcTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Candidate proof of the field integral estimates and their composition with
the actual-arc tail estimate. This file has not been compiled or audited.
It does not prove a global potential cap or the H1 endpoint.
-/

open MeasureTheory intervalIntegral

namespace KTheta.H1ActualFieldTail
noncomputable section

/-- The logarithmic field integrand is continuous when t is positive. -/
theorem field_continuous (t : ℝ) (ht : 0 < t) :
    Continuous (fun u : ℝ => Real.log (t^2 + u^2)) := by
  apply Continuous.log (by fun_prop)
  intro u
  have ht2 : 0 < t^2 := sq_pos_of_pos ht
  have hu2 : 0 ≤ u^2 := sq_nonneg u
  positivity

/-- Upper field-integral estimate on the small interval. -/
theorem small_integral_le (t : ℝ) (ht : 0 < t) :
    (∫ u in (0:ℝ)..(1/8), Real.log (t^2+u^2)) ≤
      (1/4:ℝ) * Real.log t + 1 / (1536 * t^2) := by
  have hlog : IntervalIntegrable (fun u : ℝ => Real.log (t^2+u^2))
      volume 0 (1/8) := (field_continuous t ht).intervalIntegrable _ _
  have hquad : IntervalIntegrable (fun u : ℝ => u^2 / t^2)
      volume 0 (1/8) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hupper : IntervalIntegrable
      (fun u : ℝ => 2 * Real.log t + u^2 / t^2) volume 0 (1/8) :=
    intervalIntegrable_const.add hquad
  have hmono :
      (∫ u in (0:ℝ)..(1/8), Real.log (t^2+u^2)) ≤
      ∫ u in (0:ℝ)..(1/8), (2 * Real.log t + u^2 / t^2) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hlog hupper
    intro u hu
    exact (H1FieldTailCandidate.log_square_pointwise t u ht).2
  have hsq : (∫ u in (0:ℝ)..(1/8), u^2) = (1/1536 : ℝ) := by
    norm_num [integral_pow]
  have heval : (∫ u in (0:ℝ)..(1/8), (2 * Real.log t + u^2/t^2)) =
      (1/4:ℝ) * Real.log t + 1 / (1536 * t^2) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hquad,
      intervalIntegral.integral_div, hsq, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    have ht2 : t^2 ≠ 0 := ne_of_gt (sq_pos_of_pos ht)
    field_simp [ht2]
    <;> ring
  linarith

/-- Lower field-integral estimate on the unit interval. -/
theorem large_integral_ge (t : ℝ) (ht : 0 < t) :
    2 * Real.log t ≤ (∫ u in (0:ℝ)..1, Real.log (t^2+u^2)) := by
  have hlog : IntervalIntegrable (fun u : ℝ => Real.log (t^2+u^2))
      volume 0 1 := (field_continuous t ht).intervalIntegrable _ _
  have hmono : (∫ _u in (0:ℝ)..1, (2 * Real.log t)) ≤
      ∫ u in (0:ℝ)..1, Real.log (t^2+u^2) := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hlog
    intro u hu
    exact (H1FieldTailCandidate.log_square_pointwise t u ht).1
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hmono

/-- Actual comparison-potential tail majorant with no field-integral premises.
This is still an uncompiled candidate and does not assert a global cap. -/
theorem totalPotential_le (t : ℝ) (ht : 2 ≤ t) :
    H1CircleAssembly.TotalPotential H1ActualPotential.comparisonPotential t ≤
      -(2 * Real.pi * t) + (9/4:ℝ) * Real.log t + 5/(1536*t^2) := by
  have htpos : 0 < t := by linarith
  exact H1ActualArcTail.totalPotential_le_of_field_bounds t ht
    (small_integral_le t htpos) (large_integral_ge t htpos)

end
end KTheta.H1ActualFieldTail
