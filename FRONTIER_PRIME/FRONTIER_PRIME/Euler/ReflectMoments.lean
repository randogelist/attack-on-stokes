import FRONTIER_PRIME.Euler.MomentLaw

/-! Reflection transports the negative half of the exponential moment
to the positive half. The extra density contributes the two pole terms. -/

namespace FrontierPrime.Expanded
open MeasureTheory Filter Set
set_option autoImplicit false

private theorem density_half_integral (ν : Measure ℝ) (w u : ℝ → ℝ) (hw : Measurable w)
    (hn : ∀ t, 0 < t → 0 ≤ w t) :
    (∫ t, u t ∂(ν.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (w t))) =
      ∫ t in Ioi 0, w t * u t ∂ν := by
  have hfin : ∀ᵐ t ∂ν.restrict (Ioi 0), ENNReal.ofReal (w t) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal hfin u]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [ENNReal.toReal_ofReal (hn t ht), smul_eq_mul]

private theorem reflected_density (μ : Measure ℝ) (x : ℝ) :
    (∫ t : ℝ, Real.exp (-x * t) ∂(μ.restrict (Ioi 0)).withDensity
      (fun t => ENNReal.ofReal (Real.exp t))) =
      ∫ t in Ioi 0, Real.exp ((1 - x) * t) ∂μ := by
  rw [density_half_integral μ Real.exp (fun t => Real.exp (-x * t))
    (by fun_prop) (fun t _ => (Real.exp_pos t).le)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [← Real.exp_add, show t + -x * t = (1 - x) * t by ring]

private theorem reflected_poles {a x : ℝ} (ha : 0 ≤ a) (hx : 2 ≤ x) :
    (∫ t : ℝ, Real.exp (-x * t) ∂(volume.restrict (Ioi 0)).withDensity
      (fun t => ENNReal.ofReal (a * (Real.exp t - 1)))) = a / (x * (x - 1)) := by
  have hw (t : ℝ) (ht : 0 < t) : 0 ≤ a * (Real.exp t - 1) :=
    mul_nonneg ha (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht.le))
  rw [density_half_integral volume (fun t => a * (Real.exp t - 1))
    (fun t => Real.exp (-x * t)) (by fun_prop) hw]
  have h₁ : 1 - x < 0 := by linarith
  have h₂ : -x < 0 := by linarith
  calc
    _ = ∫ t : ℝ in Ioi 0, a * (Real.exp ((1 - x) * t) - Real.exp (-x * t)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        dsimp only
        rw [show (1 - x) * t = t + -x * t by ring, Real.exp_add]
        ring
    _ = _ := by
      rw [integral_const_mul, integral_sub (integrableOn_exp_mul_Ioi h₁ 0)
        (integrableOn_exp_mul_Ioi h₂ 0), integral_exp_mul_Ioi h₁, integral_exp_mul_Ioi h₂]
      have hx0 : 0 < x := by linarith
      have hx1 : 0 < x - 1 := by linarith
      rw [mul_zero, mul_zero, Real.exp_zero, show 1 - x = -(x - 1) by ring]
      field_simp <;> ring

private theorem negative_half {μ : Measure ℝ} {x : ℝ}
    (hi : Integrable (fun t : ℝ => Real.exp (x * t)) μ) :
    (∫ t in Iio 0, Real.exp (x * t) ∂μ) =
      (∫ t : ℝ, Real.exp (-x * t) ∂(μ.map (fun t : ℝ => -t)).restrict (Ioi 0)) ∧
    Integrable (fun t : ℝ => Real.exp (-x * t))
      ((μ.map (fun t : ℝ => -t)).restrict (Ioi 0)) := by
  have hm : Measurable (fun t : ℝ => -t) := by fun_prop
  have hp : (fun t : ℝ => -t) ⁻¹' Ioi 0 = Iio 0 := by ext t; simp
  have he : AEStronglyMeasurable (fun t : ℝ => Real.exp (-x * t))
      ((μ.restrict (Iio 0)).map (fun t : ℝ => -t)) := by fun_prop
  rw [Measure.restrict_map hm measurableSet_Ioi, hp]
  constructor
  · rw [integral_map hm.aemeasurable he]
    simp only [neg_mul_neg]
  · rw [integrable_map_measure he hm.aemeasurable]
    simpa only [Function.comp_def, neg_mul_neg] using (hi.restrict (s := Iio 0))

theorem reflected_moment {μ : Measure ℝ} {a x : ℝ} (ha : 0 ≤ a) (hx : 2 ≤ x)
    (hi : Integrable (fun t : ℝ => Real.exp (x * t)) μ) (hr : ReflectMeasure μ a) :
    (∫ t : ℝ, Real.exp (x * t) ∂μ) =
      (∫ t : ℝ, Real.exp (x * t) + Real.exp ((1 - x) * t) ∂(μ.restrict (Ioi 0))) +
        a / (x * (x - 1)) := by
  have hp : Integrable (fun t : ℝ => Real.exp (x * t)) (μ.restrict (Ioi 0)) := hi.restrict
  have hs : Integrable (fun t : ℝ => Real.exp ((1 - x) * t)) (μ.restrict (Ioi 0)) := by
    refine hp.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have ht' : 0 < t := ht
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht'.le)
  obtain ⟨he, hint⟩ := negative_half hi
  rw [hr.2] at he hint
  rw [integral_add_measure hint.left_of_add_measure hint.right_of_add_measure,
    reflected_density μ x, reflected_poles ha hx] at he
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hi, compl_Ioi,
    integral_Iic_eq_integral_Iio' hr.1, he, integral_add hp hs, add_assoc]

end FrontierPrime.Expanded
