import Spine.HalfFull
import Spine.CosineBound

/-! The first cosine carries most mass on the two end intervals.
Subtract its squared value at the cutoff before comparing the weights. -/

namespace SteklovOdd

open Set MeasureTheory

private theorem cosine_excess_integral {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ Real.pi / 2) :
    (∫ x in (0 : ℝ)..Real.pi, max (Real.cos x ^ 2 - Real.cos a ^ 2) 0) =
      (∫ x in -a..a, Real.cos x ^ 2) - 2 * a * Real.cos a ^ 2 := by
  let g (x : ℝ) := max (Real.cos x ^ 2 - Real.cos a ^ 2) 0
  have hc : Continuous g := ((Real.continuous_cos.pow 2).sub continuous_const).max continuous_const
  have hmid : (∫ x in a..Real.pi - a, g x) = 0 := by
    have hab : a ≤ Real.pi - a := by linarith only [ha']
    calc
      _ = ∫ _ in a..Real.pi - a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hab] at hx
        have hπ := sub_le_self Real.pi ha
        have hu := Real.cos_le_cos_of_nonneg_of_le_pi ha (hx.2.trans hπ) hx.1
        have hl := Real.cos_le_cos_of_nonneg_of_le_pi (ha.trans hx.1) hπ hx.2
        rw [Real.cos_pi_sub] at hl
        apply max_eq_right
        linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
      _ = 0 := by simp
  have hright : (∫ x in Real.pi - a..Real.pi, g x) = ∫ x in -a..0, g x := by
    have h := intervalIntegral.integral_comp_add_right (a := -a) (b := 0) g Real.pi
    have hper (x : ℝ) : g (x + Real.pi) = g x := by
      simp only [g, Real.cos_add_pi, neg_sq]
    rw [zero_add, show -a + Real.pi = Real.pi - a by ring] at h
    simpa only [hper] using h.symm
  have hcenter : (∫ x in -a..a, g x) = ∫ x in -a..a, Real.cos x ^ 2 - Real.cos a ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (neg_le_self ha)] at hx
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x)
      (by linarith only [ha, ha'] : a ≤ Real.pi) (abs_le.mpr hx)
    rw [Real.cos_abs] at h
    have h₀ := Real.cos_nonneg_of_mem_Icc
      (show a ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith only [ha, ha'], ha'⟩)
    exact max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ h₀ h 2))
  change (∫ x in (0 : ℝ)..Real.pi, g x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (Real.pi - a)) (hc.intervalIntegrable _ _),
    hright, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-a) 0) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-a) a) (hc.intervalIntegrable _ _),
    hmid, add_zero, hcenter,
    intervalIntegral.integral_sub (f := fun x => Real.cos x ^ 2) ((Real.continuous_cos.pow 2).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem HalfWeight.cosine_bathtub {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    halfMass w Real.cos ≤ (Real.pi * t + Real.sin (Real.pi * t)) / 2 := by
  let a := Real.pi * t / 2
  have ha : 0 ≤ a := (half_pos (mul_pos Real.pi_pos ht.1)).le
  have ha' : a ≤ Real.pi / 2 := by
    have h := mul_le_mul_of_nonneg_left ht.2.le Real.pi_pos.le
    rw [mul_one] at h
    exact div_le_div_of_nonneg_right h zero_le_two
  have hc : Continuous (fun x => max (Real.cos x ^ 2 - Real.cos a ^ 2) 0) :=
    ((Real.continuous_cos.pow 2).sub continuous_const).max continuous_const
  have h : halfMass w Real.cos - Real.cos a ^ 2 * (∫ x in (0 : ℝ)..Real.pi, w x) ≤
      ∫ x in (0 : ℝ)..Real.pi, max (Real.cos x ^ 2 - Real.cos a ^ 2) 0 := by
    rw [halfMass, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hw.sq_int Real.continuous_cos)
        (hw.integrable.const_mul (Real.cos a ^ 2))]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((hw.sq_int Real.continuous_cos).sub (hw.integrable.const_mul _))
      (hc.intervalIntegrable _ _) ?_
    intro x hx
    rw [mul_comm (Real.cos a ^ 2), ← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (hw.bounds x hx).1).trans
      (mul_le_of_le_one_left (le_max_right _ _) (hw.bounds x hx).2)
  rw [hw.mass, cosine_excess_integral ha ha', show 2 * a = Real.pi * t by unfold a; ring] at h
  unfold a at h
  linarith only [h, cosine_arcs_mass t]

theorem HalfWeight.cosine_mass {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    halfMass w Real.cos ≤ oddCosRecip t * (Real.pi / 2) := by
  have h := mul_le_mul_of_nonneg_right (oddCosRecip_cosine_bound ht) Real.pi_pos.le
  rw [add_mul, div_mul_cancel₀ _ Real.pi_pos.ne'] at h
  linarith only [hw.cosine_bathtub ht, h]

theorem halfEstimate_first {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) :
    ∃ d : ℝ, halfMass w (fun x => halfSeries v 1 x - d) ≤ oddCosRecip t * halfCost v 1 := by
  refine ⟨0, ?_⟩
  have he (x : ℝ) : halfSeries v 1 x - 0 = v 0 * Real.cos x := by simp [halfSeries]
  have hc : halfCost v 1 = Real.pi / 2 * (v 0) ^ 2 := by simp [halfCost]
  have hh (x : ℝ) : w x * (v 0 * Real.cos x) ^ 2 = (v 0) ^ 2 * (w x * Real.cos x ^ 2) := by
    ring
  simp only [halfMass, he, hc, hh, intervalIntegral.integral_const_mul]
  rw [← mul_assoc, mul_comm ((v 0) ^ 2)]
  exact mul_le_mul_of_nonneg_right (hw.cosine_mass ht) (sq_nonneg _)

end SteklovOdd
