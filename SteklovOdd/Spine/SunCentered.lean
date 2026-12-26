import Spine.SunPotential
import Spine.SunReflectOrderKernel
import Spine.PeriodDensity
import Mathlib.MeasureTheory.Function.Floor

/-! A continuous periodic representative of the centered first trace.
Its full-circle density is normalized on the active set. -/

namespace SteklovOdd

open Set Filter MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

structure SunCentered (E : Set ℝ) (k c : ℝ) (g : ℝ → ℝ) : Prop where
  scale : 0 < k
  continuous : Continuous g
  periodic : Function.Periodic g (2*Real.pi)
  mean : (∫ y in E, g y) = 0
  unit : (∫ y in E, g y ^ 2) = 1
  potential : ∀ x : ℝ, k * g x = c + ∫ y in E, sunK (x-y) * g y

private theorem sun_center_integrals {E : Set ℝ} {m : ℝ} {f : ℝ → ℝ}
    (hm : 0 < m) (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi))
    (hv : volume E = ENNReal.ofReal m) (hn : sunTraceVariance m E f = 1)
    (hf : MemLp f 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi)))) :
    (∫ y in E, (f y - (∫ t in E, f t)/m)) = 0 ∧
    (∫ y in E, (f y - (∫ t in E, f t)/m)^2) = 1 := by
  let c := (∫ t in E, f t) / m
  have hi : IntegrableOn f E := IntegrableOn.mono_set (hf.integrable one_le_two) hs
  have hj : IntegrableOn (fun y => f y ^ 2) E := IntegrableOn.mono_set hf.integrable_sq hs
  have hc (d : ℝ) : IntegrableOn (fun _ : ℝ => d) E :=
    continuous_const.integrableOn_Icc.mono_set (hs.trans Ico_subset_Icc_self)
  have hvol : volume.real E = m := by rw [measureReal_def, hv, ENNReal.toReal_ofReal hm.le]
  constructor
  · rw [integral_sub hi (hc c), setIntegral_const, smul_eq_mul, hvol]
    unfold c
    field_simp
    ring
  · have hdiff : IntegrableOn (fun y => f y ^ 2 - 2*c*f y) E := hj.sub (hi.const_mul _)
    change (∫ y in E, (f y - c)^2) = 1
    simp_rw [show ∀ y, (f y - c)^2 = f y ^ 2 - 2*c*f y + c^2 from fun y => by ring]
    rw [integral_add hdiff (hc _), integral_sub hj (hi.const_mul (2*c)),
      integral_const_mul, setIntegral_const, smul_eq_mul, hvol, ← hn]
    unfold sunTraceVariance c
    field_simp
    ring

theorem SunTraceLimit.centered {E : Set ℝ} {m : ℝ} {f : ℝ → ℝ}
    (h : SunTraceLimit (steklovEig 1 E) f)
    (hm : 0 < m) (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal m) (hn : sunTraceVariance m E f = 1) :
    ∃ c g, SunCentered E (Real.pi / steklovEig 1 E) c g ∧
      ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) (2*Real.pi)), g x = f x - (∫ t in E, f t)/m := by
  let d := (∫ t in E, f t)/m
  let w (y : ℝ) := f y - d
  let k := Real.pi / steklovEig 1 E
  let P (x : ℝ) := ∫ y in E, sunK (x-y) * w y
  let g (x : ℝ) := P x / k - d
  have hp : 0 < steklovEig 1 E :=
    (show (0:ℝ) < 1/2 by norm_num).trans_le (sun_half_le_first hs he hm hv)
  have hk : 0 < k := div_pos Real.pi_pos hp
  have hw : MemLp w 2 (volume.restrict (Ico 0 (2*Real.pi))) :=
    h.square.sub (memLp_const d)
  have hc : Continuous g := ((sunK_integral_continuous hs hw).div_const k).sub continuous_const
  have ha : g =ᵐ[volume.restrict (Ico 0 (2*Real.pi))] w := by
    filter_upwards [h.potential hm hs he hv hn] with x hx
    change Real.pi * f x = steklovEig 1 E * P x at hx
    change P x / k - d = f x - d
    congr 1
    apply (div_eq_iff hk.ne').mpr
    unfold k
    field_simp
    linarith only [hx]
  have hae : g =ᵐ[volume.restrict E] w :=
    ha.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  obtain ⟨hmn, hu⟩ := sun_center_integrals hm hs hv hn h.square
  refine ⟨-(k*d), g, ⟨hk, hc, ?_, (integral_congr_ae hae).trans hmn,
    (integral_congr_ae (hae.pow_const 2)).trans hu, ?_⟩, ha⟩
  · intro x
    have hh : P (x+2*Real.pi) = P x := by
      unfold P
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      simp only [show x+2*Real.pi-y = x-y+2*Real.pi by ring, sunK_periodic (x-y)]
    unfold g
    rw [hh]
  · intro x
    have hh : (∫ y in E, sunK (x-y) * g y) = P x :=
      integral_congr_ae (hae.mono fun y hy => congrArg (sunK (x-y) * ·) hy)
    rw [hh]
    change k * (P x/k-d) = -(k*d) + P x
    rw [mul_sub, mul_div_cancel₀ _ hk.ne']
    ring

theorem sun_disk_measurable {E : Set ℝ} (he : MeasurableSet E) : Measurable (diskDensity E) := by
  have hm : Measurable (toIcoMod Real.two_pi_pos 0) := by
    have hh : toIcoMod Real.two_pi_pos 0 =
        fun x => Int.fract (x/(2*Real.pi)) * (2*Real.pi) :=
      funext (toIcoMod_eq_fract_mul Real.two_pi_pos)
    rw [hh]
    exact (measurable_id.div_const _).fract.mul_const _
  exact (measurable_const.indicator he).comp hm

theorem sun_disk_memLp {E : Set ℝ} {g : ℝ → ℝ} (he : MeasurableSet E) (hc : Continuous g) :
    MemLp (fun x => diskDensity E x * g x) 2 (volume.restrict (Ico 0 (2*Real.pi))) := by
  have hg : MemLp g 2 (volume.restrict (Ico 0 (2*Real.pi))) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  refine hg.mono ((sun_disk_measurable he).mul hc.measurable).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (diskDensity_range E x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (diskDensity_range E x).2

variable {E : Set ℝ} {k c : ℝ} {g : ℝ → ℝ}

theorem SunCentered.full (h : SunCentered E k c g) (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (he : MeasurableSet E) (x : ℝ) :
    k * g x = c + ∫ y in Ico (0:ℝ) (2*Real.pi), sunK (x-y) * (diskDensity E y * g y) := by
  rw [h.potential, ← diskDensity_mul_integral hs he, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← integral_Ico_eq_integral_Ioc]
  simp only [mul_left_comm (diskDensity E _)]

theorem SunCentered.nonconstant (h : SunCentered E k c g) : ∃ x y, g x ≠ g y := by
  by_contra! hh
  have he : (∫ y in E, g y ^ 2) = g 0 * (∫ y in E, g y) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      change g y ^ 2 = g 0 * g y
      rw [sq, hh y 0])
  rw [h.unit, h.mean, mul_zero] at he
  exact one_ne_zero he

theorem SunCentered.order (h : SunCentered E k c g) (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (he : MeasurableSet E) (hsign : SunReflectionSign (fun x => diskDensity E x * g x)) :
    SunReflectionOrder g :=
  sun_order_of_log h.scale ((diskDensity_periodic E).mul h.periodic) hsign
    (fun x => (sunK_row_memLp x).integrable_mul (sun_disk_memLp he h.continuous)) (h.full hs he)

#print axioms SunTraceLimit.centered
#print axioms SunCentered.order

end SteklovOdd
