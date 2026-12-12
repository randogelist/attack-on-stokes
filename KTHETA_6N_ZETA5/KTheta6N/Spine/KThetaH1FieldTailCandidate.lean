import KTheta6N.Spine.KTArchField

/-!
Internal, uncompiled R5 H1 tail-bound candidate. The elementary pointwise
logarithmic inequality is proposed below; lifting it to interval integrals is
NOT supplied. The final theorem retains the two exact integral inequalities
as explicit premises. It does not prove the global potential cap or H1.
No Lean compiler was invoked.
-/

namespace KTheta.H1FieldTailCandidate
noncomputable section
open MeasureTheory

/-- The individual logarithmic integrand is bounded by a quadratic error.
This candidate requires external compilation and an axiom audit. -/
theorem log_square_pointwise (t u : ℝ) (ht : 0 < t) :
    2 * Real.log t ≤ Real.log (t^2 + u^2) ∧
    Real.log (t^2 + u^2) ≤ 2 * Real.log t + u^2 / t^2 := by
  have ht2 : 0 < t^2 := sq_pos_of_pos ht
  have hv : 0 ≤ u^2 / t^2 := div_nonneg (sq_nonneg u) ht2.le
  have heq : t^2 + u^2 = t^2 * (1 + u^2 / t^2) := by
    field_simp [ne_of_gt ht2]
    <;> ring
  have hlog : Real.log (t^2 + u^2) =
      2 * Real.log t + Real.log (1 + u^2 / t^2) := by
    rw [heq, Real.log_mul (ne_of_gt ht2) (by positivity), Real.log_pow]
    norm_num
  have hlo : 0 ≤ Real.log (1 + u^2 / t^2) :=
    Real.log_nonneg (by linarith)
  have hhi := Real.log_le_sub_one_of_pos (show 0 < 1 + u^2 / t^2 by positivity)
  constructor <;> linarith

/-- The frozen compact-field estimate follows from the two displayed
interval-integral estimates. They are still open and must be proved for the
actual logarithmic integrand; no numerical certificate is assumed here. -/
theorem compactField_le_of_integral_estimates (t : ℝ)
    (hsmall : (∫ u in (0:ℝ)..(1/8), Real.log (t^2+u^2)) ≤
      (1/4:ℝ) * Real.log t + 1 / (1536 * t^2))
    (hlarge : 2 * Real.log t ≤
      (∫ u in (0:ℝ)..1, Real.log (t^2+u^2))) :
    Stage3.Arch.compactField t ≤
      -(3/4:ℝ) * Real.log t + 5 / (1536*t^2) - 2*Real.pi*t := by
  unfold Stage3.Arch.compactField
  have hfrac : (5 : ℝ) / (1536 * t^2) = 5 * (1 / (1536 * t^2)) := by
    ring
  rw [hfrac]
  nlinarith only [hsmall, hlarge]

end
end KTheta.H1FieldTailCandidate
