import Spine.SunOddTest
import Spine.SunArcSystem
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The logarithmic equation and the odd-extension integrals already
supply all the integrability used by the negative-part argument. -/

namespace SteklovOdd

open Set Filter MeasureTheory

private theorem sunD_row_of_odd {d a x : ℝ} {w : ℝ → ℝ}
    (hd : 0 ≤ d) (hπ : a ≤ Real.pi) (hx : x ∈ Ioo d a)
    (hp : SunOddRow d a w x) (hn : SunOddRow d a w (-x)) :
    Integrable (fun y => sunD x y * w y) (sunGapMeasure d a) := by
  have hp' : IntegrableOn (fun y => sunK (x-y) * sunOddTest d a w y) (Ioo d a) :=
    IntegrableOn.mono_set hp subset_union_left
  have hn' : IntegrableOn (fun y => sunK (-x-y) * sunOddTest d a w y) (Ioo d a) :=
    IntegrableOn.mono_set hn subset_union_left
  refine Integrable.congr (hp'.sub hn') ?_
  have hne : ∀ᵐ y ∂(volume : Measure ℝ), x ≠ y :=
    (Measure.ae_ne volume x).mono fun _ hy => Ne.symm hy
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a)),
    ae_restrict_of_ae hne] with y hy hxy
  change sunK (x-y) * sunOddTest d a w y - sunK (-x-y) * sunOddTest d a w y = _
  rw [← sub_mul, show -x-y = -(x+y) by ring, sunK_neg,
    sunK_sub_add ⟨hd.trans_lt hx.1, hx.2.trans_le hπ⟩
      ⟨hd.trans_lt hy.1, hy.2.trans_le hπ⟩ hxy, sunOddTest_pos hd hy]

private theorem sun_abs_slope_le {z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) :
    |z-r| ≤ z + max (-(z-r)) 0 := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hz, le_max_left (-(z-r)) (0 : ℝ)]
  · linarith only [hr, le_max_right (-(z-r)) (0 : ℝ)]

theorem SunArcEquations.rows {d a τ k : ℝ} {u z : ℝ → ℝ}
    (he : SunArcEquations d a τ k u z) (hd : 0 < d) (hπ : a ≤ Real.pi)
    (hi : SunOddIntegrable d a (sunNeg (sunSlopeDiff d z))) :
    SunRowIntegrable (sunGapMeasure d a) sunD (sunC d) (sunSlopeDiff d z) := by
  let w := sunNeg (sunSlopeDiff d z)
  have ht : SunArcTrace d a τ u z :=
    ⟨hd, he.width, he.separated, he.threshold, he.continuous, he.monotone,
      he.left, he.right, he.mean, he.integrable, he.primitive⟩
  have hmem : ∀ᵐ x ∂sunGapMeasure d a, x ∈ Ioo d a :=
    ae_restrict_mem measurableSet_Ioo
  have hD : ∀ᵐ x ∂sunGapMeasure d a, Integrable (fun y => sunD x y * w y)
      (sunGapMeasure d a) := by
    filter_upwards [hmem, hi.rows] with x hx hr
    exact sunD_row_of_odd hd.le hπ hx hr.1 hr.2
  refine ⟨?_, hD, ?_, ?_⟩
  · have hq : Integrable (sunSlopeDiff d z) (sunGapMeasure d a) := by
      have hh := (he.integrable (Real.pi+d-d) (Real.pi+d-a)).comp_sub_left (Real.pi+d)
      rw [sub_sub_cancel, sub_sub_cancel] at hh
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le he.width.le).mp
        ((he.integrable d a).sub hh)
    filter_upwards [ht.reflected_ae he.equation, hD, ht.kernel_bounds] with x hx hDx hK
    have hz : Integrable (fun y => sunD x y * z y) (sunGapMeasure d a) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le he.width.le).mp (hx.1.1 d a)
    have hC : Measurable (sunC d x) := by
      change Measurable (fun y => sunC d x y)
      unfold sunC sunD
      fun_prop
    refine (hz.add hDx).mono' (hC.aestronglyMeasurable.mul hq.aestronglyMeasurable) ?_
    filter_upwards [hK, ht.reflected_ae he.nonnegative] with y hy hzy
    change ‖sunC d x y * sunSlopeDiff d z y‖ ≤ sunD x y * z y + sunD x y * w y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1, ← mul_add]
    exact (mul_le_mul_of_nonneg_right hy.2 (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (sun_abs_slope_le hzy.1 hzy.2) (hy.1.trans hy.2))
  · have hs : IntegrableOn (fun x => sunOddTest d a w x ^ 2) (Ioo d a) :=
      hi.square.mono_set subset_union_left
    refine Integrable.congr hs ?_
    filter_upwards [hmem] with x hx
    change sunOddTest d a w x ^ 2 = w x ^ 2
    rw [sunOddTest_pos hd.le hx]
  · have hs : IntegrableOn (fun x => sunOddTest d a w x * sunOddPotential d a w x)
        (Ioo d a) := hi.quad.mono_set subset_union_left
    refine Integrable.congr hs ?_
    filter_upwards [hmem, hi.rows] with x hx hr
    have hh := (sunOddPotential_pair hd.le he.width.le hπ hx hr.1 hr.2).1
    change sunOddTest d a w x * sunOddPotential d a w x =
      w x * (∫ y, sunD x y * w y ∂sunGapMeasure d a)
    rw [sunOddTest_pos hd.le hx]
    exact congrArg (w x * ·) hh

#print axioms SunArcEquations.rows

end SteklovOdd
