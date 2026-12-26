import Spine.SunKernelL2
import Spine.SunMomentLimit
import Mathlib.MeasureTheory.Integral.Prod

/-! A single L² bound for the odd test suffices for the two kernel rows,
the squared norm and the quadratic pairing in SunOddIntegrable. -/

namespace SteklovOdd

open Set Filter MeasureTheory

private theorem sunOdd_in {d a : ℝ} (hd : 0 ≤ d) :
    sunOddDomain d a ⊆ Ioo (-a) a := by
  rintro x (hx | hx)
  · exact ⟨by linarith [hx.1, hx.2], hx.2⟩
  · exact ⟨hx.1, by linarith [hx.1, hx.2]⟩

theorem sunK_translate_sq {d a x : ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hπ : a < Real.pi) (hx : x ∈ Icc (-a) a) :
    MemLp (fun y => sunK (x-y)) 2 (volume.restrict (sunOddDomain d a)) ∧
      (∫ y in sunOddDomain d a, sunK (x-y) ^ 2) ≤
        ∫ t in Ioc (-(2*a)) (2*a), sunK t ^ 2 := by
  let T := 2*a
  have ht : 0 ≤ T := mul_nonneg zero_le_two (hd.trans ha)
  have ht' : -T ≤ T := by linarith
  have hg : IntervalIntegrable (fun t => sunK t ^ 2) volume (-T) T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht').mpr
      (sunK_sq_Icc ht (mul_lt_mul_of_pos_left hπ zero_lt_two))
  have hle : x - T ≤ x - -T := sub_le_sub_left ht' x
  have hi : IntegrableOn (fun y => sunK (x-y)^2) (Ioc (x-T) (x - -T)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hg.symm.comp_sub_left x)
  have hs : sunOddDomain d a ⊆ Ioc (x-T) (x - -T) := by
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := sunOdd_in hd hy
    unfold T
    constructor <;> linarith [hx.1, hx.2]
  have hm : Measurable (fun y : ℝ => sunK (x-y)) :=
    sunK_measurable.comp (measurable_const.sub measurable_id)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (hi.mono_set hs), ?_⟩
  have he := intervalIntegral.integral_comp_sub_left (a := x-T) (b := x - -T)
    (fun t => sunK t ^ 2) x
  rw [sub_sub_cancel, sub_sub_cancel, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le ht'] at he
  exact (setIntegral_mono_set hi (Eventually.of_forall (fun _ => sq_nonneg _))
    (Eventually.of_forall (fun _ hy => hs hy))).trans_eq he

theorem sun_odd_integrable {d a : ℝ} {w : ℝ → ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hπ : a < Real.pi)
    (hw : MemLp (sunOddTest d a w) 2 (volume.restrict (sunOddDomain d a))) :
    SunOddIntegrable d a w := by
  let μ := (volume : Measure ℝ).restrict (sunOddDomain d a)
  let W := sunOddTest d a w
  haveI : IsFiniteMeasure μ := by
    unfold μ
    apply isFiniteMeasure_restrict.mpr
    exact ne_of_lt ((measure_mono (sunOdd_in hd)).trans_lt (by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top))
  have hr {x : ℝ} (hx : x ∈ Icc (-a) a) : SunOddRow d a w x :=
    (sunK_translate_sq hd ha hπ hx).1.integrable_mul hw
  refine ⟨?_, hw.integrable_sq, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
      with x hx
    exact ⟨hr ⟨by linarith [hx.1], hx.2.le⟩,
      hr ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  have hK : Measurable (fun p : ℝ × ℝ => sunK (p.1-p.2)) :=
    sunK_measurable.comp (measurable_fst.sub measurable_snd)
  have hW : AEStronglyMeasurable (fun p : ℝ × ℝ => W p.2) (μ.prod μ) :=
    hw.aestronglyMeasurable.comp_snd
  have hm : AEStronglyMeasurable (sunOddPotential d a w) μ :=
    (hK.aestronglyMeasurable.mul hW).integral_prod_right'
  have hi : Integrable W μ := MemLp.integrable one_le_two (show MemLp W 2 μ from hw)
  let C := Real.sqrt (∫ t in Ioc (-(2*a)) (2*a), sunK t ^ 2) *
    Real.sqrt (∫ y in sunOddDomain d a, W y ^ 2)
  refine Integrable.mul_bdd (c := C) hi hm ?_
  have hmem : ∀ᵐ x ∂μ, x ∈ sunOddDomain d a :=
    ae_restrict_mem (measurableSet_Ioo.union measurableSet_Ioo)
  filter_upwards [hmem] with x hx
  obtain ⟨h₁, h₂⟩ := sunK_translate_sq hd ha hπ (Ioo_subset_Icc_self (sunOdd_in hd hx))
  rw [Real.norm_eq_abs]
  exact (sun_moment_pair_le h₁ hw (subset_refl _)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _))

#print axioms sunK_translate_sq
#print axioms sun_odd_integrable

end SteklovOdd
