import Spine.SunAxisMeasure
import Spine.SunAxisPrimitive
import Spine.SunAxisSlope

/-! Apply the single-window Stieltjes identity at both tails.
The two outer boundary terms vanish by periodicity and the interior
heights have opposite signs, yielding a sum of the two kernel columns. -/

namespace SteklovOdd

open Set MeasureTheory

theorem SunAxisProfile.slope_primitive {a b τ k c : ℝ} {u : ℝ → ℝ}
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (h : SunAxisProfile a b τ k c u) (hd : SunDrop u μ) :
    ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi →
      (∫ x in l..r, sunDropSlope μ a b τ k x) = u l-u r := by
  intro l r hl hlr hr
  have ha := h.width.trans_le h.order
  have h₀ : (∫ x in l..r, sunK (x-0)-sunK (x+0)) = 0 := by simp
  have he (x : ℝ) : sunK (x+Real.pi) = sunK (x-Real.pi) := by
    rw [show x+Real.pi = x-Real.pi+2*Real.pi by ring, sunK_periodic (x-Real.pi)]
  have hπ : (∫ x in l..r, sunK (x-Real.pi)-sunK (x+Real.pi)) = 0 := by simp [he]
  have h₁ := sun_axis_primitive (μ := μ) sunK_intervalIntegrable h.continuous hd
    (le_refl 0) ha.le (by linarith only [h.width, h.separated]) l r
  have h₂ := sun_axis_primitive (μ := μ) (s := Real.pi-b) (t := Real.pi)
    sunK_intervalIntegrable h.continuous hd (by linarith only [ha, h.separated])
    (sub_le_self _ h.width.le) le_rfl l r
  rw [h.left, h₀] at h₁
  rw [h.right, hπ] at h₂
  apply mul_left_cancel₀ h.scale.ne'
  rw [sunDropSlope_integral μ a b τ h.scale hl hlr hr, mul_sub k (u l), h.potential l, h.potential r]
  symm
  linear_combination h₁ + h₂

#print axioms SunAxisProfile.slope_primitive

end SteklovOdd
