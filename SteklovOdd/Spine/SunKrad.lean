import Spine.SunAbelKernel
import Spine.SunKernelL2
import Spine.SunMomentLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Abel regularization of the full-circle logarithmic potential.
Every translate has the same squared error integral. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory

noncomputable def sunKrad (r t : ℝ) : ℝ := -Real.log (sunAbelRadius r t)

theorem sunKrad_hasSum {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    HasSum (fun i : ℕ => r^(i+1) / ((i+1:ℕ):ℝ) * Real.cos (((i+1:ℕ):ℝ)*t))
      (sunKrad r t) := sunAbel_cos hr t

theorem sunK_periodic : Function.Periodic sunK (2*Real.pi) := by
  intro t
  unfold sunK
  rw [show (t+2*Real.pi)/2=t/2+Real.pi by ring, Real.sin_add_pi, abs_neg]

theorem sunKrad_cont {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : Continuous (sunKrad r) := by
  have hc : Continuous (sunAbelRadius r) := by unfold sunAbelRadius; fun_prop
  exact (hc.log (fun t => (sunAbelRadius_pos hr t).ne')).neg

theorem sunKrad_periodic {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    Function.Periodic (sunKrad r) (2*Real.pi) := by
  intro t
  have hh : sunAbelRadius r (t+2*Real.pi) = sunAbelRadius r t := by
    apply (sq_eq_sq₀ (sunAbelRadius_pos hr _).le (sunAbelRadius_pos hr _).le).mp
    rw [sunAbelRadius_sq hr.1.le, sunAbelRadius_sq hr.1.le, Real.cos_add_two_pi]
  unfold sunKrad
  rw [hh]

theorem sunK_row_memLp (x : ℝ) :
    MemLp (fun y => sunK (x-y)) 2 (volume.restrict (Ico 0 (2*Real.pi))) := by
  have hp : Function.Periodic (fun t => sunK t ^ 2) (2*Real.pi) := by
    intro t
    rw [sunK_periodic t]
  have hi : IntervalIntegrable (fun t => sunK t ^ 2) volume (-Real.pi) (-Real.pi+2*Real.pi) := by
    rw [show -Real.pi+2*Real.pi=Real.pi by ring]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mpr
      (sunK_sq_Icc Real.pi_pos.le (by linarith [Real.pi_pos]))
  have h := (hp.intervalIntegrable Real.two_pi_pos.ne' hi x (x-2*Real.pi)).comp_sub_left x
  rw [sub_self, sub_sub_cancel] at h
  have hm : Measurable (fun y => sunK (x-y)) :=
    sunK_measurable.comp (measurable_const.sub measurable_id)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  unfold IntegrableOn
  rw [restrict_Ico_eq_restrict_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp h

private theorem sunKrad_est {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    1-r ≤ sunAbelRadius r t ∧ sunAbelRadius r t ≤ 2 := by
  have ha := sunAbelRadius_pos hr t
  have hh := sunAbelRadius_sq hr.1.le t
  constructor
  · apply (sq_le_sq₀ (sub_nonneg.mpr hr.2.le) ha.le).mp
    nlinarith only [hh, mul_le_mul_of_nonneg_left (Real.cos_le_one t) hr.1.le]
  · apply (sq_le_sq₀ ha.le zero_le_two).mp
    nlinarith only [hh, mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) hr.1.le,
      mul_nonneg (sub_nonneg.mpr hr.2.le) (show (0:ℝ) ≤ 3+r by linarith [hr.1])]

private theorem sunKrad_bound {r t : ℝ} (hr : r ∈ Ioo (1/2:ℝ) 1)
    (ht : 0 < sunAbelRadius 1 t) :
    (sunKrad r t - sunK t)^2 ≤ 2*((Real.log 2)^2 + (sunK t)^2) := by
  have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have ha := sunAbelRadius_pos hr' t
  have he : sunAbelRadius r t ^ 2 = (1-r)^2 + r * sunAbelRadius 1 t ^ 2 := by
    rw [sunAbelRadius_sq hr'.1.le, sunAbelRadius_sq zero_le_one]
    ring
  have hle : sunAbelRadius 1 t ≤ 2*sunAbelRadius r t := by
    apply (sq_le_sq₀ ht.le (by positivity)).mp
    nlinarith only [he, sq_nonneg (1-r), mul_nonneg (sub_nonneg.mpr hr.1.le)
      (sq_nonneg (sunAbelRadius 1 t)), sq_nonneg (sunAbelRadius 1 t)]
  have hl := Real.log_le_log ht hle
  rw [Real.log_mul two_ne_zero ha.ne'] at hl
  have hu := Real.log_le_log ha (sunKrad_est hr' t).2
  have hb : sunK t = -Real.log (sunAbelRadius 1 t) := by rw [sunAbelRadius_one, sunK]
  have hw : |sunKrad r t - sunK t| ≤ Real.log 2 + |sunK t| := by
    unfold sunKrad
    exact abs_le.mpr ⟨by linarith [le_abs_self (sunK t)], by linarith [abs_nonneg (sunK t)]⟩
  have hv := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs] at hv
  nlinarith only [hv, sq_nonneg (Real.log 2 - |sunK t|), sq_abs (sunK t)]

private theorem sunKrad_off :
    ∀ᵐ t ∂volume.restrict (Ioo (-Real.pi) Real.pi), 0 < sunAbelRadius 1 t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 0)] with t ht ht'
  rw [sunAbelRadius_one]
  refine mul_pos zero_lt_two ?_
  rcases lt_or_gt_of_ne ht' with h|h
  · rw [← abs_neg, ← Real.sin_neg]
    exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1])).ne'
  · exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])).ne'

theorem sunKrad_L2 :
    Tendsto (fun r => ∫ t in Ioo (-Real.pi) Real.pi, (sunKrad r t - sunK t)^2)
      (𝓝[<] (1:ℝ)) (𝓝 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)
  have he : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo (1/2:ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  have hi : Integrable (fun t => sunK t ^ 2) μ :=
    (sunK_sq_Icc Real.pi_pos.le (by linarith [Real.pi_pos])).mono_set Ioo_subset_Icc_self
  have hd : Integrable (fun t => 2*((Real.log 2)^2 + (sunK t)^2)) μ :=
    ((integrable_const _).add hi).const_mul _
  have hh : (∫ _ : ℝ, (0:ℝ) ∂μ) = 0 := by simp
  rw [← hh]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hd ?_
  · filter_upwards [he] with r hr
    have hm := (sunKrad_cont (r := r) ⟨by linarith [hr.1], hr.2⟩).measurable
    exact ((continuous_pow 2).measurable.comp (hm.sub sunK_measurable)).aestronglyMeasurable
  · filter_upwards [he] with r hr
    filter_upwards [sunKrad_off] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sunKrad_bound hr ht
  · filter_upwards [sunKrad_off] with t ht
    have hc : Continuous (fun r => sunAbelRadius r t) := by unfold sunAbelRadius; fun_prop
    have hl : Tendsto (fun r => sunKrad r t) (𝓝[<] (1:ℝ)) (𝓝 (sunK t)) := by
      have h := (((hc.tendsto 1).log ht.ne').neg).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      rw [sunAbelRadius_one] at h
      exact h
    simpa only [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0)] using ((hl.sub_const (sunK t)).pow 2)

#print axioms sunKrad_L2
#print axioms sunK_row_memLp

end SteklovOdd
