import Spine.MirrorBound

/-! Only the original trace needs to have zero weighted mean.
The approximating trial may be centered independently. -/

namespace SteklovOdd

open Set MeasureTheory

structure HalfWeight (w : ℝ → ℝ) (t : ℝ) : Prop where
  integrable : IntervalIntegrable w volume 0 Real.pi
  bounds : ∀ x ∈ Icc (0 : ℝ) Real.pi, w x ∈ Icc (0 : ℝ) 1
  mass : (∫ x in (0 : ℝ)..Real.pi, w x) = Real.pi * t

noncomputable def halfMass (w f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, w x * (f x)^2

variable {w f g : ℝ → ℝ} {t : ℝ}

theorem HalfWeight.sq_int (hw : HalfWeight w t) (hf : Continuous f) :
    IntervalIntegrable (fun x => w x * (f x)^2) volume 0 Real.pi :=
  hw.integrable.mul_continuousOn (hf.pow 2).continuousOn

theorem HalfWeight.mass_le (hw : HalfWeight w t) (hf : Continuous f) :
    halfMass w f ≤ ∫ x in (0 : ℝ)..Real.pi, (f x)^2 := by
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    (hw.sq_int hf) ((hf.pow 2).intervalIntegrable _ _) ?_
  intro x hx
  exact mul_le_of_le_one_left (sq_nonneg _) (hw.bounds x hx).2

private theorem center_pointwise (f g c d s w : ℝ) (hw : 0 ≤ w) (hs : 0 ≤ s) :
    s * (w * f ^ 2) ≤ (1+s) * (w * (f - (c+g))^2) +
      (1+s)*s * (w * (g-d)^2) + (2*s*(c+d)) * (w*f) := by
  have h := mul_nonneg hw (add_nonneg (sq_nonneg (f - (c+g) - s*(g-d)))
    (mul_nonneg hs (sq_nonneg (c+d))))
  linarith only [h]

theorem HalfWeight.centered_estimate (hw : HalfWeight w t) (hf : Continuous f)
    (hg : Continuous g) (hz : (∫ x in (0 : ℝ)..Real.pi, w x * f x) = 0)
    (c d : ℝ) {s : ℝ} (hs : 0 < s) :
    s * halfMass w f ≤ (1+s) * (∫ x in (0 : ℝ)..Real.pi, (f x - (c + g x))^2) +
      (1+s)*s * halfMass w (fun x => g x - d) := by
  let e := fun x => f x - (c + g x)
  let h := fun x => g x - d
  have he : Continuous e := hf.sub (continuous_const.add hg)
  have hh : Continuous h := hg.sub continuous_const
  have hl := (hw.integrable.mul_continuousOn hf.continuousOn).const_mul (2*s*(c+d))
  have hi := (hw.sq_int he).const_mul (1+s)
  have hj := (hw.sq_int hh).const_mul ((1+s)*s)
  have hcmp : s * halfMass w f ≤ (1+s) * halfMass w e + (1+s)*s * halfMass w h +
      2*s*(c+d) * (∫ x in (0 : ℝ)..Real.pi, w x * f x) := by
    unfold halfMass
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add hi hj, ← intervalIntegral.integral_add (hi.add hj) hl]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le ((hw.sq_int hf).const_mul s)
      ((hi.add hj).add hl) ?_
    intro x hx
    exact center_pointwise (f x) (g x) c d s (w x) (hw.bounds x hx).1 hs.le
  rw [hz, mul_zero, add_zero] at hcmp
  exact hcmp.trans (add_le_add (mul_le_mul_of_nonneg_left (hw.mass_le he)
    (add_nonneg zero_le_one hs.le)) le_rfl)

end SteklovOdd
