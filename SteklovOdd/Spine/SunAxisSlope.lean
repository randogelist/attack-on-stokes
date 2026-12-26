import Spine.SunAxisFubini

/-! The reflected potential of the Stieltjes drop and the two endpoint
masses is integrable. Its diagonal singularities and the two endpoint
columns may be discarded when checking the sign almost everywhere. -/

namespace SteklovOdd

open Set Filter MeasureTheory

noncomputable def sunDropField (μ : Measure ℝ) (a b τ x : ℝ) : ℝ :=
  (∫ y in Ioc (0:ℝ) a, sunDX x y ∂μ) +
  (∫ y in Ioc (Real.pi-b) Real.pi, sunDX x y ∂μ) +
  τ * (sunDX x a + sunDX x (Real.pi-b))

noncomputable def sunDropSlope (μ : Measure ℝ) (a b τ k : ℝ) : ℝ → ℝ :=
  (Ioc (0:ℝ) Real.pi).indicator (fun x => sunDropField μ a b τ x / k)

theorem sunDropSlope_eq (μ : Measure ℝ) (a b τ : ℝ) {k x : ℝ}
    (hk : 0 < k) (hx : x ∈ Ioc (0:ℝ) Real.pi) :
    k * sunDropSlope μ a b τ k x = sunDropField μ a b τ x := by
  rw [sunDropSlope, indicator_of_mem hx, ← mul_div_assoc, mul_div_cancel_left₀ _ hk.ne']

local instance sunDropFinite (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (s t : ℝ) :
    IsFiniteMeasure (μ.restrict (Ioc s t)) :=
  isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne

private theorem sunDropField_part (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (s t : ℝ) :
    IntegrableOn (fun x => ∫ y in Ioc s t, sunDX x y ∂μ) (Ioc (0:ℝ) Real.pi) :=
  (sunDX_integrable (μ.restrict (Ioc s t))).integral_prod_left

theorem sunDropSlope_integrable (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (a b τ k : ℝ) :
    Integrable (sunDropSlope μ a b τ k) := by
  have hf : IntegrableOn (sunDropField μ a b τ) (Ioc (0:ℝ) Real.pi) :=
    ((sunDropField_part μ 0 a).add (sunDropField_part μ (Real.pi-b) Real.pi)).add
      (((sunDX_column a).add (sunDX_column (Real.pi-b))).const_mul τ)
  exact (integrable_indicator_iff measurableSet_Ioc).mpr (Integrable.div_const hf k)

private theorem sunDropField_pos {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) Real.pi)
    (hy : y ∈ Ioo (0:ℝ) Real.pi) (hne : x ≠ y) : 0 ≤ sunDX x y := by
  rw [sunDX, sunK_sub_add hx hy hne]
  exact (sunD_pos hx.1 hx.2 hy.1 hy.2 hne).le

theorem sunDropSlope_nonneg (μ : Measure ℝ) [NullSingletonClass μ] {a b τ k : ℝ}
    (ha : a ∈ Ioo (0:ℝ) Real.pi) (hb : Real.pi-b ∈ Ioo (0:ℝ) Real.pi)
    (hτ : 0 < τ) (hk : 0 < k) :
    ∀ᵐ x, 0 ≤ sunDropSlope μ a b τ k x := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) Real.pi,
    Measure.ae_ne volume a, Measure.ae_ne volume (Real.pi-b)] with x hxπ hxa hxb
  by_cases hx : x ∈ Ioc (0:ℝ) Real.pi
  · have hx' : x ∈ Ioo (0:ℝ) Real.pi := ⟨hx.1, lt_of_le_of_ne hx.2 hxπ⟩
    have hu (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ Real.pi) :
        0 ≤ ∫ y in Ioc s t, sunDX x y ∂μ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioc (a := s) (b := t)),
        ae_restrict_of_ae (Measure.ae_ne μ Real.pi), ae_restrict_of_ae (Measure.ae_ne μ x)]
        with y hy hyπ hyx
      exact sunDropField_pos hx' ⟨hs.trans_lt hy.1, lt_of_le_of_ne (hy.2.trans ht) hyπ⟩ hyx.symm
    rw [sunDropSlope, indicator_of_mem hx, sunDropField]
    exact div_nonneg (add_nonneg
      (add_nonneg (hu 0 a le_rfl ha.2.le) (hu _ Real.pi hb.1.le le_rfl))
      (mul_nonneg hτ.le (add_nonneg (sunDropField_pos hx' ha hxa) (sunDropField_pos hx' hb hxb))))
      hk.le
  · simp [sunDropSlope, hx]

theorem sunDropSlope_integral (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (a b τ : ℝ)
    {k l r : ℝ} (hk : 0 < k) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ Real.pi) :
    k * (∫ x in l..r, sunDropSlope μ a b τ k x) =
      (∫ y in Ioc (0:ℝ) a, (∫ x in l..r, sunK (x-y) - sunK (x+y)) ∂μ) +
      (∫ y in Ioc (Real.pi-b) Real.pi, (∫ x in l..r, sunK (x-y) - sunK (x+y)) ∂μ) +
      τ * ((∫ x in l..r, sunK (x-a) - sunK (x+a)) +
        (∫ x in l..r, sunK (x-(Real.pi-b)) - sunK (x+(Real.pi-b)))) := by
  have hs : Ioc l r ⊆ Ioc (0:ℝ) Real.pi :=
    fun _ hx => ⟨hl.trans_lt hx.1, hx.2.trans hr⟩
  have he : k * (∫ x in l..r, sunDropSlope μ a b τ k x) =
      ∫ x in l..r, sunDropField μ a b τ x := by
    rw [intervalIntegral.integral_of_le hlr, intervalIntegral.integral_of_le hlr,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := l) (b := r))]
      with x hx using sunDropSlope_eq μ a b τ hk (hs hx)
  have hi (s t : ℝ) : IntervalIntegrable (fun x => ∫ y in Ioc s t, sunDX x y ∂μ) volume l r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr
      ((sunDropField_part μ s t).mono_set hs)
  have hj (y : ℝ) : IntervalIntegrable (fun x => sunDX x y) volume l r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr ((sunDX_column y).mono_set hs)
  rw [he]
  unfold sunDropField
  rw [intervalIntegral.integral_add ((hi 0 a).add (hi (Real.pi-b) Real.pi))
        (((hj a).add (hj (Real.pi-b))).const_mul τ),
      intervalIntegral.integral_add (hi 0 a) (hi (Real.pi-b) Real.pi),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hj a) (hj (Real.pi-b)),
      sunDX_fubini (μ.restrict (Ioc 0 a)) hl hlr hr,
      sunDX_fubini (μ.restrict (Ioc (Real.pi-b) Real.pi)) hl hlr hr] <;> rfl

#print axioms sunDropSlope_eq
#print axioms sunDropSlope_integrable
#print axioms sunDropSlope_nonneg
#print axioms sunDropSlope_integral

end SteklovOdd
