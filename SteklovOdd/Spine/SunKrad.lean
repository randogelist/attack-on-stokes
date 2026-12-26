import Spine.SunAbelKernel
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.MetricSpace.Pseudo.Basic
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
    simp only [sunK_periodic t]
  have hi : IntervalIntegrable (fun t => sunK t ^ 2) volume (-Real.pi) (-Real.pi+2*Real.pi) := by
    rw [show -Real.pi+2*Real.pi=Real.pi by ring]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mpr
      (sunK_sq_Icc Real.pi_pos.le (by linarith [Real.pi_pos]))
  have h := (hp.intervalIntegrable Real.two_pi_pos.ne' hi x (x-2*Real.pi)).comp_sub_left x
  rw [sub_self, sub_sub_cancel] at h
  have hm : Measurable (fun y => sunK (x-y)) :=
    sunK_measurable.comp (measurable_const.sub measurable_id)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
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


theorem sunKrad_uniform {E : Set ℝ} {w : ℝ → ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (hw : MemLp w 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) :
    TendstoUniformly (fun r x => ∫ y in E, sunKrad r (x-y) * w y)
      (fun x => ∫ y in E, sunK (x-y) * w y) (𝓝[<] (1:ℝ)) := by
  let B := Real.sqrt (∫ y in Ico (0:ℝ) (2*Real.pi), w y ^ 2)
  have he := ((Real.continuous_sqrt.tendsto 0).comp sunKrad_L2).mul_const B
  rw [Real.sqrt_zero, zero_mul] at he
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num), he.eventually (gt_mem_nhds hε)]
    with r hr hεr
  intro x
  have hc : Continuous (fun y => sunKrad r (x-y)) :=
    (sunKrad_cont hr).comp (continuous_const.sub continuous_id)
  have hm : MemLp (fun y => sunKrad r (x-y)) 2 (volume.restrict (Ico 0 (2*Real.pi))) := by
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
    exact (intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le).mp
      ((hc.pow 2).intervalIntegrable _ _)
  have h₁ : IntegrableOn (fun y => sunKrad r (x-y) * w y) (Ico 0 (2*Real.pi)) :=
    hm.integrable_mul hw
  have h₂ : IntegrableOn (fun y => sunK (x-y) * w y) (Ico 0 (2*Real.pi)) :=
    (sunK_row_memLp x).integrable_mul hw
  let F (t : ℝ) := (sunKrad r t - sunK t) ^ 2
  have hp : Function.Periodic F (2*Real.pi) := by
    intro t
    unfold F
    rw [sunK_periodic t, sunKrad_periodic hr t]
  have htr : (∫ y in Ico (0:ℝ) (2*Real.pi), F (x-y)) = ∫ y in Ioo (-Real.pi) Real.pi, F y := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_comp_sub_left F, sub_zero, restrict_Ioo_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    simpa only [sub_add_cancel, show -Real.pi+2*Real.pi = Real.pi by ring] using
      hp.intervalIntegral_add_eq (x-2*Real.pi) (-Real.pi)
  rw [dist_comm, Real.dist_eq, ← integral_sub (h₁.mono_set hs) (h₂.mono_set hs)]
  simp_rw [← sub_mul]
  have hb := sun_moment_pair_le (hm.sub (sunK_row_memLp x)) hw hs
  change _ ≤ Real.sqrt (∫ y in Ico (0:ℝ) (2*Real.pi), F (x-y)) * B at hb
  rw [htr] at hb
  exact lt_of_le_of_lt hb hεr

theorem sunKrad_integral_tendsto {E : Set ℝ} {w : ℝ → ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (hw : MemLp w 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) (x : ℝ) :
    Tendsto (fun r => ∫ y in E, sunKrad r (x-y) * w y) (𝓝[<] (1:ℝ))
      (𝓝 (∫ y in E, sunK (x-y) * w y)) :=
  (sunKrad_uniform hs hw).tendsto_at x

theorem sunK_integral_continuous {E : Set ℝ} {w : ℝ → ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (hw : MemLp w 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) :
    Continuous (fun x => ∫ y in E, sunK (x-y) * w y) := by
  refine (sunKrad_uniform hs hw).continuous (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
  let C := |Real.log (1-r)| + |Real.log 2|
  have hw' : IntegrableOn w (Ico 0 (2*Real.pi)) := hw.integrable one_le_two
  have hi := Integrable.const_mul (Integrable.abs (hw'.mono_set hs)) C
  have hc := sunKrad_cont hr
  refine continuous_iff_continuousAt.mpr ?_
  intro x
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · refine Eventually.of_forall fun t => ?_
    have ht : Continuous (fun y => sunKrad r (t-y)) := hc.comp (continuous_const.sub continuous_id)
    exact ht.aestronglyMeasurable.mul (hw'.mono_set hs).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun y => ?_
    have hl := Real.log_le_log (sub_pos.mpr hr.2) (sunKrad_est hr (t-y)).1
    have hu := Real.log_le_log (sunAbelRadius_pos hr _) (sunKrad_est hr (t-y)).2
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    unfold sunKrad C
    rw [abs_neg]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log (1-r)), abs_nonneg (Real.log 2)],
      by linarith [le_abs_self (Real.log 2), abs_nonneg (Real.log (1-r))]⟩
  · refine Eventually.of_forall fun y => ?_
    have h : Continuous (fun t => sunKrad r (t-y) * w y) :=
      (hc.comp (continuous_id.sub continuous_const)).mul continuous_const
    exact h.tendsto x

#print axioms sunKrad_integral_tendsto
#print axioms sunK_integral_continuous

end SteklovOdd
