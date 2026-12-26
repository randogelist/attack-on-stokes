import Spine.SunGap

/-! Subtract the original equations at reflected points. The extra part
of the larger arc is nonnegative, and the threshold term is strict. -/

namespace SteklovOdd

open Set Filter MeasureTheory

namespace SunArcTrace

variable {d a τ k : ℝ} {u z : ℝ → ℝ}

private theorem diff_row {x : ℝ}
    (hx : SunLogRow d a τ k z x) (hr : SunLogRow d a τ k z (sunR d x)) :
    k * sunSlopeDiff d z x =
      (∫ y in (0 : ℝ)..a, sunC d x y * z y) +
      (∫ y in sunR d a..Real.pi, sunC d x y * z y) +
      τ * (sunC d x a + sunC d x (sunR d a)) := by
  have he (l r : ℝ) : (∫ y in l..r, sunC d x y * z y) =
      (∫ y in l..r, sunD x y * z y) - ∫ y in l..r, sunD (sunR d x) y * z y := by
    simp only [sunC, sub_mul]
    exact intervalIntegral.integral_sub (hx.1 l r) (hr.1 l r)
  rw [sunSlopeDiff, mul_sub, hx.2, hr.2, he, he]
  unfold sunC
  ring

private theorem sunC_int {x : ℝ}
    (hx : SunLogRow d a τ k z x) (hr : SunLogRow d a τ k z (sunR d x)) (l r : ℝ) :
    IntervalIntegrable (fun y => sunC d x y * z y) volume l r := by
  simp only [sunC, sub_mul]
  exact (hx.1 l r).sub (hr.1 l r)

private theorem paired_bound (h : SunArcTrace d a τ u z)
    (hz : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) Real.pi), 0 ≤ z y)
    {x : ℝ} (hI : x ∈ Ioo d a)
    (hx : SunLogRow d a τ k z x) (hr : SunLogRow d a τ k z (sunR d x))
    (hi : Integrable (fun y => sunC d x y * sunSlopeDiff d z y) (sunGapMeasure d a)) :
    (∫ y, sunC d x y * sunSlopeDiff d z y ∂sunGapMeasure d a) ≤
      (∫ y in d..a, sunC d x y * z y) +
        ∫ y in sunR d a..Real.pi, sunC d x y * z y := by
  let f (y : ℝ) := sunC d x y * z y
  have hf : ∀ l r, IntervalIntegrable f volume l r := sunC_int hx hr
  have hfr : IntervalIntegrable (fun y => f (sunR d y)) volume d a := by
    have hh := (hf (Real.pi+d-d) (Real.pi+d-a)).comp_sub_left (Real.pi+d)
    rw [sub_sub_cancel, sub_sub_cancel] at hh
    exact hh
  have hchange : (∫ y in sunR d a..Real.pi, f y) = ∫ y in d..a, f (sunR d y) := by
    unfold sunR
    rw [intervalIntegral.integral_comp_sub_left, add_sub_cancel_right]
  change _ ≤ (∫ y in d..a, f y) + ∫ y in sunR d a..Real.pi, f y
  rw [hchange, ← intervalIntegral.integral_add (hf d a) hfr,
    intervalIntegral.integral_of_le h.width.le, ← restrict_Ioo_eq_restrict_Ioc]
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le h.width.le).mp ((hf d a).add hfr)
  refine integral_mono_ae hi hi' ?_
  have hn : ∀ᵐ y ∂(volume : Measure ℝ), x ≠ y := by
    have hh : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := Measure.ae_ne volume x
    exact hh.mono fun _ hy => Ne.symm hy
  filter_upwards [h.reflected_ae hz, ae_restrict_of_ae hn,
    ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))] with y hy hne hY
  have hp := sunC_pair_pos h.gap hI.1 (hI.2.trans h.separated) hY.1
    (hY.2.trans h.separated) hne
  change sunC d x y * (z y - z (sunR d y)) ≤
    sunC d x y * z y + sunC d x (sunR d y) * z (sunR d y)
  linarith only [mul_nonneg hp.le hy.2]

theorem gap_strict (h : SunArcTrace d a τ u z)
    (hz : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) Real.pi), 0 ≤ z y)
    (he : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) Real.pi), SunLogRow d a τ k z x)
    (hu : SunDualData (sunGapMeasure d a) sunD (sunC d) (sunSlopeDiff d z) k) :
    ∀ᵐ x ∂sunGapMeasure d a,
      (∫ y, sunC d x y * sunSlopeDiff d z y ∂sunGapMeasure d a) < k * sunSlopeDiff d z x := by
  filter_upwards [h.reflected_ae he, hu.rowC,
    ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))] with x hx hi hI
  have ht := sunC_pair_pos h.gap hI.1 (hI.2.trans h.separated) h.width h.separated hI.2.ne
  have hp := mul_pos h.threshold ht
  have hb := h.paired_bound hz hI hx.1 hx.2 hi
  have hd := h.width
  have ha := h.separated
  have hn : 0 ≤ ∫ y in (0 : ℝ)..d, sunC d x y * z y := by
    rw [intervalIntegral.integral_of_le h.gap.le, ← restrict_Ioo_eq_restrict_Ioc]
    apply integral_nonneg_of_ae
    have hz' := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo le_rfl (show d ≤ Real.pi by linarith)) hz
    filter_upwards [hz', ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := d))]
      with y hy hY
    exact mul_nonneg (sunC_pos h.gap hI.1 (hI.2.trans ha) hY.1
      (hY.2.trans (hd.trans ha)) (hY.2.trans hI.1).ne').le hy
  rw [diff_row hx.1 hx.2, ← intervalIntegral.integral_add_adjacent_intervals
    (sunC_int hx.1 hx.2 0 d) (sunC_int hx.1 hx.2 d a)]
  linarith only [hn, hb, hp]

/-- Reflection eliminates the unequal-width alternative before any use of
first-index minimization. The original equation and the dual test estimate
are still explicit hypotheses. -/
theorem impossible_of_log (h : SunArcTrace d a τ u z) (hk : 0 < k)
    (hz : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) Real.pi), 0 ≤ z y)
    (he : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) Real.pi), SunLogRow d a τ k z x)
    (hu : SunDualData (sunGapMeasure d a) sunD (sunC d) (sunSlopeDiff d z) k) : False :=
  h.impossible_of_slope (sun_nonneg_of_kernel hk h.kernel_bounds (h.gap_strict hz he hu) hu)

end SunArcTrace

#print axioms SunArcTrace.gap_strict
#print axioms SunArcTrace.impossible_of_log

end SteklovOdd
