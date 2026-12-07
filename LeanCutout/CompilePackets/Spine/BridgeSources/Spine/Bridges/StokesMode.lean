import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AttackOnStokes.Bridges.StokesMode

open MeasureTheory Set Filter
open scoped Interval Topology

noncomputable section

/-- Integrating-factor solution in a single real spectral coordinate. -/
def solution (rate a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-rate * t) * (a + ∫ s in 0..t, Real.exp (rate*s) * f s)

@[simp] theorem solution_zero (rate a : ℝ) (f : ℝ → ℝ) : solution rate a f 0 = a := by
  simp [solution]

theorem ac_and_ode {T : ℝ} (rate a : ℝ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T) :
    AbsolutelyContinuousOnInterval (solution rate a f) 0 T ∧
    ∀ᵐ t, t ∈ uIcc (0:ℝ) T →
      HasDerivAt (solution rate a f) (f t - rate * solution rate a f t) t := by
  let g (t : ℝ) := Real.exp (rate * t) * f t
  have hg : IntervalIntegrable g volume 0 T :=
    hf.continuousOn_mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => a) 0 T :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  have he : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-rate * t)) := by fun_prop
  constructor
  · exact he.contDiffOn.absolutelyContinuousOnInterval.fun_mul
      (hc.fun_add (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc))
  · filter_upwards [hg.ae_hasDerivAt_integral] with t ht htT
    have dE := (((hasDerivAt_id t).const_mul (-rate)).exp)
    have dI := (ht htT 0 left_mem_uIcc).const_add a
    have d := dE.mul dI
    have cancel : Real.exp (-rate*t) * Real.exp (rate*t) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    apply d.congr_deriv
    unfold solution g
    simp only [id_eq, mul_one]
    linear_combination (f t) * cancel

/-- Exact energy at both endpoints for L² forcing. The rate multiplies the
change in the squared state, with no derivative required at either endpoint. -/
theorem square_balance {T : ℝ} (hT : 0 ≤ T) (rate a : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    let y := solution rate a f
    (∫ t in 0..T, f t ^ 2) = (∫ t in 0..T, (f t - rate*y t) ^ 2) +
      (∫ t in 0..T, (rate*y t) ^ 2) + rate * (y T ^ 2 - a ^ 2) := by
  let y := solution rate a f
  have hi : IntervalIntegrable f volume 0 T := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (hf.integrable (by norm_num))
  obtain ⟨hac, hode⟩ := ac_and_ode rate a hi
  have hy : ContinuousOn y (Icc 0 T) := (uIcc_of_le hT) ▸ hac.continuousOn
  have hmy : MemLp y 2 (volume.restrict (Icc 0 T)) :=
    (memLp_two_iff_integrable_sq (hy.aestronglyMeasurable measurableSet_Icc)).mpr
      ((hy.pow 2).integrableOn_compact isCompact_Icc)
  have hyv : MemLp (fun t => rate*y t) 2 (volume.restrict (Icc 0 T)) := hmy.const_mul rate
  have hd : MemLp (fun t => f t - rate*y t) 2 (volume.restrict (Icc 0 T)) := hf.sub hyv
  have hsq {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Icc 0 T))) :
      IntervalIntegrable (fun t => (g t)^2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg.integrable_sq
  have energy : (∫ t in 0..T, 2 * (f t - rate*y t) * y t) = y T ^ 2 - a ^ 2 := by
    have E := hac.integral_deriv_mul_eq_sub hac
    calc
      _ = ∫ t in 0..T, deriv y t * y t + y t * deriv y t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hode] with t h ht
        rw [(h ((uIcc_of_le hT).symm ▸ Ioc_subset_Icc_self ((uIoc_of_le hT) ▸ ht))).deriv]
        ring
      _ = _ := by simpa [y, pow_two] using E
  change _ = _ + _ + rate * (y T ^ 2 - a ^ 2)
  rw [← energy, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hsq hd) (hsq hyv)]
  have cross : IntervalIntegrable (fun t => rate * (2*(f t - rate*y t)*y t)) volume 0 T := by
    apply IntervalIntegrable.const_mul
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    have hprod := hd.integrable_mul hmy
    simpa only [IntegrableOn, Pi.mul_apply, mul_assoc] using hprod.const_mul 2
  rw [← intervalIntegral.integral_add ((hsq hd).add (hsq hyv)) cross]
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- Young's inequality for the trace, with the torus condition m ≤ 2λ. -/
theorem trace_bound {T ν l m : ℝ} (hT : 0 ≤ T) (hν : 0 < ν) (hm : 0 ≤ m)
    (hgap : m ≤ 2*l) (a : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    m * solution (ν*l) a f T ^ 2 ≤ m * a ^ 2 + (∫ t in 0..T, f t^2) / ν := by
  let y := solution (ν*l) a f
  have hi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hf.integrable (by norm_num))
  obtain ⟨hac, hode⟩ := ac_and_ode (ν*l) a hi
  have E := hac.integral_deriv_mul_eq_sub hac
  have hiY := (hac.intervalIntegrable_deriv.mul_continuousOn hac.continuousOn).add
    (hac.intervalIntegrable_deriv.continuousOn_mul hac.continuousOn)
  have hiF := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hf.integrable_sq
  have cmp : (∫ t in 0..T, ν * m * (deriv y t * y t + y t * deriv y t))
      ≤ ∫ t in 0..T, f t ^ 2 := by
    apply intervalIntegral.integral_mono_ae_restrict hT (hiY.const_mul (ν*m)) hiF
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hode] with t hd ht
    have d : deriv y t = f t - ν*l*y t := (hd ((uIcc_of_le hT).symm ▸ ht)).deriv
    change ν*m*(deriv y t*y t+y t*deriv y t) ≤ f t^2
    rw [d]
    nlinarith only [sq_nonneg (f t - ν*m*y t),
      mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hgap)) (sq_nonneg (ν*y t))]
  rw [intervalIntegral.integral_const_mul] at cmp
  change (∫ x in 0..T, deriv y x * y x + y x * deriv y x) = y T * y T - y 0 * y 0 at E
  rw [E, show y 0 = a from solution_zero _ _ _] at cmp
  have h := (le_div_iff₀ hν).mpr (show (m * y T ^ 2 - m * a ^ 2) * ν ≤ (∫ t in 0..T, f t^2) by nlinarith only [cmp])
  change m * y T ^ 2 ≤ _
  linarith only [h]


/-- The nonnegative parts of the square identity also bound the smoothing
integral with the explicit ratio between the shifted weight and eigenvalue. -/
theorem smoothing_bound {T ν l m g : ℝ} (hT : 0 ≤ T) (hν : 0 < ν)
    (hl : 0 ≤ l) (hlm : l ≤ m) (hml : m ≤ g*l)
    (a : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    ν * m^2 * (∫ t in 0..T, solution (ν*l) a f t ^ 2) ≤
      g^2 * (m * a^2 + (∫ t in 0..T, f t^2)/ν) := by
  let y := solution (ν*l) a f
  let F := ∫ t in 0..T, f t ^ 2
  let D := ∫ t in 0..T, (f t - ν*l*y t)^2
  let Y := ∫ t in 0..T, y t^2
  have bal := square_balance hT (ν*l) a hf
  have extract : (∫ t in 0..T, (ν*l*y t)^2) = (ν*l)^2 * Y := by
    simp [Y, mul_pow, intervalIntegral.integral_const_mul]
  change F = D + (∫ t in 0..T, (ν*l*y t)^2) + ν*l*(y T^2-a^2) at bal
  rw [extract] at bal
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
  have b : ν*l^2*Y ≤ m*a^2 + F/ν := by
    have inner : ν*l^2*Y - m*a^2 ≤ F/ν := (le_div_iff₀ hν).mpr (by
      nlinarith only [bal, hD, mul_nonneg (mul_nonneg hν.le hl) (sq_nonneg (y T)),
        mul_nonneg (mul_nonneg hν.le (sub_nonneg.mpr hlm)) (sq_nonneg a)])
    linarith only [inner]
  calc
    ν*m^2*Y ≤ ν*(g*l)^2*Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hl.trans hlm) hml 2) hν.le) hY
    _ = g^2*(ν*l^2*Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b (sq_nonneg _)


/-- Equal-rate evolution preserves every scalar linear constraint shared by
the initial values and the a.e. forcing. This applies to conjugate pairs and
to the dot product of a velocity coefficient with its frequency. -/
theorem sum_solution_zero {I : Type*} (S : Finset I) (c a : I → ℝ) (f : I → ℝ → ℝ)
    (rate : ℝ) {T t : ℝ} (ht : t ∈ Icc 0 T)
    (hf : ∀ i ∈ S, MemLp (f i) 2 (volume.restrict (Icc 0 T)))
    (ha : ∑ i ∈ S, c i * a i = 0)
    (hforce : ∀ᵐ r ∂volume.restrict (Icc 0 T), ∑ i ∈ S, c i * f i r = 0) :
    ∑ i ∈ S, c i * solution rate (a i) (f i) t = 0 := by
  let G (i : I) (r : ℝ) := c i * (Real.exp (rate*r) * f i r)
  have hi (i : I) (h : i ∈ S) : IntervalIntegrable (G i) volume 0 t := by
    have H := (hf i h).mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)
    have H' := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (H.integrable (by norm_num))
    exact (H'.continuousOn_mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)).const_mul _
  have van : (∫ r in 0..t, ∑ i ∈ S, G i r) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    apply integral_eq_zero_of_ae
    have ev := ae_restrict_of_ae_restrict_of_subset
      (show Ioc (0 : ℝ) t ⊆ Icc 0 T from fun _ h => ⟨h.1.le,h.2.trans ht.2⟩) hforce
    filter_upwards [ev] with r hr
    calc
      _ = Real.exp (rate*r) * ∑ i ∈ S, c i * f i r := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; unfold G; ring
      _ = 0 := by rw [hr,mul_zero]
  have sumE : ∑ i ∈ S, c i * solution rate (a i) (f i) t =
      Real.exp (-rate*t) * ((∑ i ∈ S, c i * a i) + ∫ r in 0..t, ∑ i ∈ S, G i r) := by
    rw [intervalIntegral.integral_finsetSum hi, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold solution G
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [sumE,ha,van]; ring


theorem solution_eq_const_mul (rate c a b : ℝ) (f g : ℝ → ℝ) {T t : ℝ}
    (ht : t ∈ Icc 0 T) (hb : b = c*a)
    (hfg : ∀ᵐ r ∂volume.restrict (Icc 0 T), g r = c*f r) :
    solution rate b g t = c * solution rate a f t := by
  have eq : (∫ r in 0..t, Real.exp (rate*r) * g r) = c * ∫ r in 0..t, Real.exp (rate*r) * f r := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    have ev := ae_restrict_of_ae_restrict_of_subset
      (show Ioc (0 : ℝ) t ⊆ Icc 0 T from fun _ h => ⟨h.1.le,h.2.trans ht.2⟩) hfg
    filter_upwards [ev] with x hx; rw [hx]; ring
  unfold solution
  rw [eq,hb]; ring

end
end AttackOnStokes.Bridges.StokesMode
