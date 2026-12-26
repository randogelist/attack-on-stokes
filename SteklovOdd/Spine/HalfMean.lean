import Spine.HalfWeight

/-! The weighted average is a common center for all approximate upper
bounds. A sequence of auxiliary thresholds therefore needs no compactness. -/

namespace SteklovOdd

open Set MeasureTheory

noncomputable def halfMean (w f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..Real.pi, w x * f x) / (Real.pi * t)

variable {w f : ℝ → ℝ} {t : ℝ}

theorem HalfWeight.center_formula (hw : HalfWeight w t) (hf : Continuous f) (d : ℝ) :
    halfMass w (fun x => f x - d) = halfMass w f -
      2 * d * (∫ x in (0 : ℝ)..Real.pi, w x * f x) + d ^ 2 * (Real.pi * t) := by
  have he (x : ℝ) : w x * (f x - d)^2 =
      w x * (f x)^2 - 2 * d * (w x * f x) + d^2 * w x := by ring
  have hi := hw.sq_int hf
  have hj := (hw.integrable.mul_continuousOn hf.continuousOn).const_mul (2 * d)
  have hk := hw.integrable.const_mul (d^2)
  simp only [halfMass, he]
  rw [intervalIntegral.integral_add (f := fun x => w x * (f x)^2 - 2*d*(w x*f x))
    (hi.sub hj) hk, intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hw.mass]

theorem HalfWeight.center_minimal (hw : HalfWeight w t) (ht : 0 < t)
    (hf : Continuous f) (d : ℝ) :
    halfMass w (fun x => f x - halfMean w f t) ≤ halfMass w (fun x => f x - d) := by
  have hp := mul_pos Real.pi_pos ht
  have h : halfMean w f t * (Real.pi * t) = ∫ x in (0 : ℝ)..Real.pi, w x * f x :=
    div_mul_cancel₀ _ hp.ne'
  rw [hw.center_formula hf, hw.center_formula hf, ← h]
  linarith only [mul_nonneg hp.le (sq_nonneg (d - halfMean w f t))]

end SteklovOdd
