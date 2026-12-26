import Spine.SunOddTest
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! The logarithmic singularity on every compact subinterval of
(-2π, 2π) is square integrable. The bounded remainder is the logarithm
of sinc evaluated at the half angle. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory

private theorem sun_log_sq_interval (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => (Real.log x)^2) volume a b := by
  apply intervalIntegrable_of_even (fun x => by rw [Real.log_neg_eq_log])
  intro x hx
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(Real.log t)^2‖ ≤ ‖t ^ (-(1/2) : ℝ)‖ := by
    simpa only [Real.rpow_two, sq_abs, one_mul] using
      (isLittleO_abs_log_rpow_rpow_nhdsGT_zero 2 (show -(1/2 : ℝ) < 0 by norm_num)).bound
        (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨c, hc, hbound⟩ := Metric.mem_nhdsWithin_iff.mp he
  apply IntervalIntegrable.trans (b := c)
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le]
    have hi : IntegrableOn (fun t : ℝ => t ^ (-(1/2) : ℝ)) (Ioo 0 c) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have hm : Measurable (fun x : ℝ => (Real.log x)^2) := by fun_prop
    refine Integrable.mono hi hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := c))]
      with t ht
    have hh : t ∈ Metric.ball (0 : ℝ) c := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2
    exact hbound ⟨hh, ht.1⟩
  · apply ContinuousOn.intervalIntegrable
    refine (continuousOn_id.log ?_).pow 2
    intro t ht
    exact ((lt_min hc hx).trans_le ht.1).ne'

private theorem sun_sinc_pos {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    0 < Real.sinc t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [← Real.sinc_neg, Real.sinc_of_ne_zero (neg_pos.mpr h).ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by linarith [ht.1]))
      (neg_pos.mpr h)
  · simp [h]
  · rw [Real.sinc_of_ne_zero h.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h ht.2) h

private theorem sunK_sinc {t : ℝ} (ht : 0 < Real.sinc (t/2)) :
    sunK t = -(Real.log t + Real.log (Real.sinc (t/2))) := by
  by_cases h : t = 0
  · simp [h, sunK]
  have he : t * Real.sinc (t/2) = 2 * Real.sin (t/2) := by
    rw [Real.sinc_of_ne_zero (div_ne_zero h two_ne_zero)]
    field_simp
  have h' := congrArg (fun x : ℝ => Real.log |x|) he
  change Real.log |t * Real.sinc (t/2)| = Real.log |2 * Real.sin (t/2)| at h'
  rw [Real.log_abs, Real.log_mul h ht.ne', abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h'
  exact congrArg Neg.neg h'.symm

theorem sunK_measurable : Measurable sunK := by
  unfold sunK
  fun_prop

theorem sunK_sq_Icc {T : ℝ} (hT : 0 ≤ T) (hπ : T < 2*Real.pi) :
    IntegrableOn (fun t => sunK t ^ 2) (Icc (-T) T) := by
  let I := Icc (-T) T
  have hl : -T ≤ T := by linarith
  have hp (t : ℝ) (ht : t ∈ I) : 0 < Real.sinc (t/2) := by
    apply sun_sinc_pos
    constructor <;> linarith [ht.1, ht.2]
  let g (t : ℝ) := Real.log (Real.sinc (t/2))
  have hc : ContinuousOn g I := by
    have hh : Continuous (fun t : ℝ => Real.sinc (t/2)) :=
      Real.continuous_sinc.comp (continuous_id.div_const 2)
    exact hh.continuousOn.log (fun t ht => (hp t ht).ne')
  have hg : IntegrableOn (fun t => g t ^ 2) I :=
    (hc.pow 2).integrableOn_Icc
  have hf : IntegrableOn (fun t => Real.log t ^ 2) I :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mp (sun_log_sq_interval _ _)
  have hm : Measurable (fun t => sunK t ^ 2) := (continuous_pow 2).measurable.comp sunK_measurable
  refine Integrable.mono' (Integrable.const_mul (hf.add hg) 2) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := -T) (b := T))]
    with t ht
  change ‖sunK t ^ 2‖ ≤ 2 * (Real.log t ^ 2 + g t ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sunK_sinc (hp t ht)]
  change (-(Real.log t + g t))^2 ≤ _
  linarith only [sq_nonneg (Real.log t - g t)]

#print axioms sunK_sq_Icc

end SteklovOdd
