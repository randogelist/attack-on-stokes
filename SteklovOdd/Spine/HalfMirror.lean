import Spine.HalfWeight

/-! On a sector with angular endpoints a,b, the even reflection consists
of two copies of the same weighted half-period. -/

namespace SteklovOdd

open Set MeasureTheory

noncomputable def sectorWeight (Γ : Set ℝ) (a b x : ℝ) : ℝ :=
  diskDensity Γ (a + (b - a) / Real.pi * x)

theorem mirror_twice {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ x in -Real.pi..Real.pi, f (mirrorArg a b x)) =
      2 * ∫ x in (0 : ℝ)..Real.pi, f (a + (b - a) / Real.pi * x) := by
  have hc := div_pos (sub_pos.mpr hab) Real.pi_pos
  rw [integral_mirrorArg hab f hf, intervalIntegral.integral_comp_add_mul f hc.ne' a,
    mul_zero, add_zero, div_mul_cancel₀ _ Real.pi_pos.ne', add_comm a (b - a),
    sub_add_cancel, inv_div, smul_eq_mul, ← mul_assoc, ← mul_div_assoc]

theorem sectorWeight_half {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b t : ℝ} (hab : a < b)
    (hw : (∫ x in -Real.pi..Real.pi, diskDensity Γ (mirrorArg a b x)) =
      2 * Real.pi * t) : HalfWeight (sectorWeight Γ a b) t := by
  constructor
  · have hi := ((diskDensity_integrable hm a b).comp_add_left a).comp_mul_left
      (c := (b - a) / Real.pi)
    have he : (b - a) / ((b - a) / Real.pi) = Real.pi := by
      rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (sub_pos.mpr hab).ne']
    rw [sub_self, zero_div, he] at hi
    exact hi
  · exact fun _ _ => diskDensity_range _ _
  · rw [mirror_twice hab _ (diskDensity_integrable hm)] at hw
    unfold sectorWeight
    linarith only [hw]

end SteklovOdd
