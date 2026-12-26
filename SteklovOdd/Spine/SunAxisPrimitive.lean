import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A Stieltjes integration-by-parts identity on a single window.
The triangular Fubini argument uses only interval integrability of the
kernel. The decreasing trace can have a singular derivative measure. -/

namespace SteklovOdd

open Set Filter MeasureTheory

private theorem sun_axis_triangle {f : ℝ → ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {s t : ℝ} (hst : s ≤ t) (hf : IntervalIntegrable f volume s t) :
    IntegrableOn (fun y => ∫ x in s..y, f x) (Ioc s t) μ ∧
    (∫ x in s..t, f x * μ.real (Ioc x t)) = ∫ y in Ioc s t, (∫ x in s..y, f x) ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioc s t)
  let ρ := μ.restrict (Ioc s t)
  haveI : IsFiniteMeasure ρ := by
    unfold ρ
    exact isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let D := {p : ℝ × ℝ | p.1 < p.2}
  let F := D.indicator (fun p : ℝ × ℝ => f p.1 * (1:ℝ))
  have hm : MeasurableSet D := measurableSet_lt measurable_fst measurable_snd
  have hf' : Integrable f ν := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hf
  have hz : Integrable (fun _ : ℝ => (1:ℝ)) ρ := integrable_const _
  have hF : Integrable F (ν.prod ρ) := (hf'.mul_prod hz).indicator hm
  have hx : (fun x => ∫ y, F (x,y) ∂ρ) =ᵐ[ν] fun x => f x * μ.real (Ioc x t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := s) (b := t))]
      with x hx
    have hc : Ioi x ∩ Ioc s t = Ioc x t := by
      ext y
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hx.1.trans h.1, h.2⟩⟩
    change (∫ y in Ioc s t, (Ioi x).indicator (fun _ => f x * (1:ℝ)) y ∂μ) = _
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hc, setIntegral_const, smul_eq_mul, mul_one, mul_comm]
  have hy : (fun y => ∫ x, F (x,y) ∂ν) =ᵐ[ρ] fun y => ∫ x in s..y, f x := by
    filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioc (a := s) (b := t))]
      with y hy
    have hc : Iio y ∩ Ioc s t = Ioo s y := by
      ext x
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hy.2⟩⟩
    change (∫ x in Ioc s t, (Iio y).indicator (fun v => f v * (1:ℝ)) x) = _
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hc, restrict_Ioo_eq_restrict_Ioc, intervalIntegral.integral_of_le hy.1.le]
    simp only [mul_one]
  refine ⟨hF.integral_prod_right.congr hy, ?_⟩
  rw [intervalIntegral.integral_of_le hst]
  exact (integral_congr_ae hx).symm.trans
    ((integral_integral_swap (f := fun x y => F (x,y)) hF).trans (integral_congr_ae hy))

theorem sun_axis_parts {J f u : ℝ → ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {s t : ℝ} (hu : Continuous u) (hst : s ≤ t) (hf : IntervalIntegrable f volume s t)
    (hJ : ∀ y, (∫ x in s..y, f x) = J y - J s)
    (hp : ∀ x ∈ Icc s t, μ.real (Ioc x t) = u x - u t) :
    (∫ y in s..t, f y * u y) = J t * u t - J s * u s + ∫ y in Ioc s t, J y ∂μ := by
  obtain ⟨hi, he⟩ := sun_axis_triangle (μ := μ) hst hf
  haveI : IsFiniteMeasure (μ.restrict (Ioc s t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hl : (∫ x in s..t, f x * μ.real (Ioc x t)) =
      ∫ x in s..t, f x * u x - f x * u t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    intro x hx
    change f x * μ.real (Ioc x t) = f x * u x - f x * u t
    rw [hp x hx, mul_sub]
  rw [hl, intervalIntegral.integral_sub (hf.mul_continuousOn hu.continuousOn) (hf.mul_const _),
    intervalIntegral.integral_mul_const, hJ t] at he
  have hr : (∫ y in Ioc s t, J y ∂μ) =
      ∫ y in Ioc s t, ((∫ x in s..y, f x) + J s) ∂μ := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change J y = (∫ x in s..y, f x) + J s
    rw [hJ y, sub_add_cancel]
  rw [hr, integral_add hi (integrable_const (J s)), setIntegral_const, smul_eq_mul,
    hp s ⟨le_rfl, hst⟩]
  linear_combination he

private theorem sun_axis_H_int {K : ℝ → ℝ} (hK : ∀ a b, IntervalIntegrable K volume a b)
    (x s t : ℝ) :
    IntervalIntegrable (fun y => K (x-y)) volume s t ∧
    IntervalIntegrable (fun y => K (x+y)) volume s t := by
  constructor
  · simpa only [sub_sub_cancel] using (hK (x-s) (x-t)).comp_sub_left x
  · simpa only [add_sub_cancel_right] using (hK (s+x) (t+x)).comp_add_left x

theorem sun_axis_kernel_diff {K : ℝ → ℝ} (hK : ∀ a b, IntervalIntegrable K volume a b)
    (s t l r : ℝ) :
    (∫ y in s..t, (K (l-y)+K (l+y)) - (K (r-y)+K (r+y))) =
      (∫ x in l..r, K (x-t)-K (x+t)) - (∫ x in l..r, K (x-s)-K (x+s)) := by
  have hl := sun_axis_H_int hK l s t
  have hr := sun_axis_H_int hK r s t
  have hm (y : ℝ) : IntervalIntegrable (fun x => K (x-y)) volume l r := by
    simpa only [sub_add_cancel] using (hK (l-y) (r-y)).comp_sub_right y
  have hp (y : ℝ) : IntervalIntegrable (fun x => K (x+y)) volume l r := by
    simpa only [add_sub_cancel_right] using (hK (l+y) (r+y)).comp_add_right y
  let V (b : ℝ) := ∫ x in (0:ℝ)..b, K x
  have hv (a b : ℝ) : (∫ x in a..b, K x) = V b - V a := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hK 0 a) (hK a b)
  rw [intervalIntegral.integral_sub (hl.1.add hl.2) (hr.1.add hr.2),
    intervalIntegral.integral_add hl.1 hl.2, intervalIntegral.integral_add hr.1 hr.2,
    intervalIntegral.integral_sub (hm t) (hp t), intervalIntegral.integral_sub (hm s) (hp s)]
  simp only [intervalIntegral.integral_comp_sub_left K, intervalIntegral.integral_comp_add_left K,
    intervalIntegral.integral_comp_sub_right K, intervalIntegral.integral_comp_add_right K, hv]
  ring

theorem sun_axis_primitive {K u : ℝ → ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {s t : ℝ}
    (hK : ∀ a b, IntervalIntegrable K volume a b) (hu : Continuous u)
    (hprim : ∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi →
      μ.real (Ioc a b) = u a - u b)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Real.pi) (l r : ℝ) :
    (∫ y in s..t, (K (l-y)+K (l+y))*u y) - (∫ y in s..t, (K (r-y)+K (r+y))*u y) =
      (∫ x in l..r, K (x-t)-K (x+t))*u t - (∫ x in l..r, K (x-s)-K (x+s))*u s +
      (∫ y in Ioc s t, (∫ x in l..r, K (x-y)-K (x+y)) ∂μ) := by
  have hl := sun_axis_H_int hK l s t
  have hr := sun_axis_H_int hK r s t
  have hL := hl.1.add hl.2
  have hR := hr.1.add hr.2
  rw [← intervalIntegral.integral_sub (hL.mul_continuousOn hu.continuousOn)
    (hR.mul_continuousOn hu.continuousOn)]
  simp only [← sub_mul]
  exact sun_axis_parts (J := fun y => ∫ x in l..r, K (x-y)-K (x+y))
    hu hst (hL.sub hR) (fun y => sun_axis_kernel_diff hK s y l r)
    (fun x hx => hprim x t (hs.trans hx.1) hx.2 ht)

#print axioms sun_axis_parts
#print axioms sun_axis_kernel_diff
#print axioms sun_axis_primitive

end SteklovOdd
