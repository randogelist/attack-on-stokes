import Spine.SunKernelL2

/-! A uniform square-integral estimate on the positive semicircle.
Since sin((x+y)/2) ≤ 1 and D ≥ 0, the sole term requiring an L² bound
is K(x-y). Its argument stays inside [-π,π]. -/

namespace SteklovOdd

open Set Filter MeasureTheory

private noncomputable def sunEulerBound : ℝ :=
  2 * ((∫ t in Ioc (-Real.pi) Real.pi, sunK t ^ 2) +
    ∫ _x in Ioo (0 : ℝ) Real.pi, Real.log 2 ^ 2)

private theorem sunEuler_upper {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) Real.pi)
    (hy : y ∈ Ioo (0 : ℝ) Real.pi) (hne : x ≠ y) :
    sunD x y ^ 2 ≤ 2 * (sunK (x-y)^2 + Real.log 2 ^ 2) := by
  have hp := Real.sin_pos_of_pos_of_lt_pi (show 0 < (x+y)/2 by linarith [hx.1, hy.1])
    (by linarith [hx.2, hy.2])
  have hlo := Real.log_le_log (mul_pos zero_lt_two (abs_pos.mpr hp.ne'))
    (mul_le_of_le_one_right zero_le_two (Real.abs_sin_le_one ((x+y)/2)))
  have hu : sunD x y ≤ sunK (x-y) + Real.log 2 := by
    rw [← sunK_sub_add hx hy hne,
      show sunK (x+y) = -Real.log (2 * |Real.sin ((x+y)/2)|) from rfl, sub_neg_eq_add]
    exact add_le_add le_rfl hlo
  have hh := pow_le_pow_left₀ (sunD_pos hx.1 hx.2 hy.1 hy.2 hne).le hu 2
  linarith only [hh, sq_nonneg (sunK (x-y) - Real.log 2)]

theorem sunD_columns : ∃ M : ℝ, ∀ y ∈ Ioo (0 : ℝ) Real.pi,
    MemLp (fun x => sunD x y) 2 (volume.restrict (Ioo (0 : ℝ) Real.pi)) ∧
      (∫ x in Ioo (0 : ℝ) Real.pi, sunD x y ^ 2) ≤ M := by
  refine ⟨sunEulerBound, ?_⟩
  intro y hy
  let S := Ioo (0 : ℝ) Real.pi
  let J := Ioc (y - Real.pi) (y - -Real.pi)
  have hl : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hi : IntervalIntegrable (fun t => sunK t ^ 2) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr
      (sunK_sq_Icc Real.pi_pos.le (by linarith [Real.pi_pos]))
  have hle := sub_le_sub_left hl y
  have hj : IntegrableOn (fun x => sunK (y-x)^2) J :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hi.symm.comp_sub_left y)
  have hs : S ⊆ J := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hK := intervalIntegral.integral_comp_sub_left (a := y-Real.pi) (b := y - -Real.pi)
    (fun t => sunK t ^ 2) y
  rw [sub_sub_cancel, sub_sub_cancel, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hl] at hK
  have hsmall := setIntegral_mono_set (s := S) hj
    (Eventually.of_forall (fun _ => sq_nonneg _))
    (Eventually.of_forall (fun _ hx => hs hx))
  have hc : IntegrableOn (fun _ : ℝ => Real.log 2 ^ 2) S := by
    unfold S
    exact integrable_const _
  let M (x : ℝ) := 2 * (sunK (y-x)^2 + Real.log 2 ^ 2)
  have hM : IntegrableOn M S := Integrable.const_mul ((hj.mono_set hs).add hc) 2
  have hD : Measurable (fun x => sunD x y) := by unfold sunD; fun_prop
  have hb : ∀ᵐ x ∂volume.restrict S, sunD x y ^ 2 ≤ M x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := Real.pi)),
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) y)] with x hx hne
    unfold M
    rw [← sunK_neg (y-x), neg_sub]
    exact sunEuler_upper hx hy hne
  have hsq : IntegrableOn (fun x => sunD x y ^ 2) S := by
    have hm : Measurable (fun x => sunD x y ^ 2) := (continuous_pow 2).measurable.comp hD
    refine Integrable.mono' hM hm.aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨(memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mpr hsq,
    (integral_mono_ae hsq hM hb).trans ?_⟩
  unfold M sunEulerBound
  rw [integral_const_mul, integral_add (hj.mono_set hs) hc]
  exact mul_le_mul_of_nonneg_left (add_le_add (hsmall.trans_eq hK) le_rfl) zero_le_two

#print axioms sunD_columns

end SteklovOdd
