import Spine.SunMomentLimit
import Spine.SunVariance

/-! A dual bound at finite degree. Subtract the trial's mean on the
competitor before applying Cauchy-Schwarz, preserving the pairing. -/

namespace SteklovOdd

open Set Filter MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem sun_dual_trial {E : Set ℝ} {g : ℝ → ℝ} {L : ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi)) (he : MeasurableSet E) (hv : 0 < volume E)
    (hl : 0 < L) (hb : L ≤ steklovEig 1 E)
    (hg : MemLp g 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi))))
    (hm : (∫ x in E, g x) = 0) (hu : (∫ x in E, g x ^ 2) = 1) (p : TrigPoly) :
    Real.pi * (∫ x in E, g x * trigEval p x)^2 ≤ Real.pi / L * dirichletEnergy p := by
  let f (x : ℝ) := trigEval p x - sunMean E p
  have hc := (analyticOnNhd_trigEval p).continuous
  have hLp {v : ℝ → ℝ} (h : Continuous v) : MemLp v 2 (volume.restrict E) :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
      ((h.pow 2).integrableOn_Icc.mono_set (hs.trans Ico_subset_Icc_self))
  have hg' := hg.mono_measure (Measure.restrict_mono hs le_rfl)
  have hi : IntegrableOn g E := IntegrableOn.mono_set (hg.integrable one_le_two) hs
  have hEq : (∫ x in E, g x * f x) = ∫ x in E, g x * trigEval p x := by
    unfold f
    simp_rw [mul_sub]
    have hj : IntegrableOn (fun x => g x * trigEval p x) E := hg'.integrable_mul (hLp hc)
    rw [integral_sub hj (hi.mul_const (sunMean E p)),
      integral_mul_const, hm, zero_mul, sub_zero]
  have hf : Continuous f := hc.sub continuous_const
  have ha := sun_moment_pair_le hg' (hLp hf) (Subset.rfl : E ⊆ E)
  rw [hEq, hu, Real.sqrt_one, one_mul] at ha
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hsq
  have hm' : L * (∫ x in E, g x * trigEval p x)^2 ≤ dirichletEnergy p :=
    (mul_le_mul_of_nonneg_left hsq hl.le).trans
      ((first_lower_iff_variance hs he hv).mp hb p)
  calc
    _ = (Real.pi / L) * (L * (∫ x in E, g x * trigEval p x)^2) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hl.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' (div_nonneg Real.pi_pos.le hl.le)

#print axioms sun_dual_trial

end SteklovOdd
