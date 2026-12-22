import Mathlib

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace AnnihilatorPNT

def density (F : ℝ → ℝ) (t : ℝ) : ℝ := F t / t ^ 2

def annihilator (F : ℝ → ℝ) (x : ℝ) : ℝ := F (2 * x) - 2 * F x

/-- The two terms share one finite cutoff. The limit below is a signed limit. -/
def cutoff (F : ℝ → ℝ) (Y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Y, annihilator F x / x ^ 2

/-- BX-37. Integrability of F(t)/t² at zero controls the lower boundary. -/
theorem dyadic_boundary (F : ℝ → ℝ)
    (hF : ∀ a b, IntervalIntegrable (density F) volume a b) (Y : ℝ) :
    cutoff F Y = 2 * ∫ t in Y..(2 * Y), density F t := by
  have h₂ : IntervalIntegrable (fun x => density F (2 * x)) volume 0 Y := by
    have hh := (hF 0 (2 * Y)).comp_mul_left (c := (2 : ℝ))
    rw [zero_div, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hh
    exact hh
  have hfun : (fun x : ℝ => annihilator F x / x ^ 2) =
      fun x => 4 * density F (2 * x) - 2 * density F x := by
    funext x
    by_cases hx : x = 0
    · simp [hx, density]
    · unfold annihilator density
      field_simp
      <;> ring
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := Y) (density F) 2
  rw [smul_eq_mul, mul_zero] at hs
  have hj := intervalIntegral.integral_add_adjacent_intervals (hF 0 Y) (hF Y (2 * Y))
  unfold cutoff
  rw [hfun, intervalIntegral.integral_sub (h₂.const_mul 4) ((hF 0 Y).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith only [hs, hj]

/-- A uniform error on a single dyadic interval suffices. -/
theorem cutoff_error (F : ℝ → ℝ)
    (hF : ∀ a b, IntervalIntegrable (density F) volume a b)
    {Y c δ : ℝ} (hy : 0 < Y) (hd : 0 ≤ δ)
    (he : ∀ t ∈ Set.Ioc Y (2 * Y), |F t / t - c| ≤ δ) :
    |cutoff F Y - 2 * Real.log 2 * c| ≤ 2 * δ := by
  have hy₂ : Y ≤ 2 * Y := by linarith
  have hg : IntervalIntegrable (fun t : ℝ => 1 / t) volume Y (2 * Y) := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.div continuousOn_id ?_
    intro t ht
    rw [Set.uIcc_of_le hy₂] at ht
    exact (hy.trans_le ht.1).ne'
  have hp : (∫ t in Y..(2 * Y), 1 / t) = Real.log 2 := by
    rw [integral_one_div_of_pos hy (show 0 < 2 * Y by linarith),
      mul_div_cancel_right₀ _ hy.ne']
  let g : ℝ → ℝ := fun t => density F t - c * (1 / t)
  have hb : ‖∫ t in Y..(2 * Y), g t‖ ≤ δ / Y * |2 * Y - Y| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hy₂] at ht
    have ht₀ := hy.trans ht.1
    have e : g t = (F t / t - c) / t := by
      unfold g density
      field_simp
      <;> ring
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos ht₀]
    exact (div_le_div_of_nonneg_right (he t ht) ht₀.le).trans
      (div_le_div_of_nonneg_left hd hy ht.1.le)
  unfold g at hb
  rw [intervalIntegral.integral_sub (hF Y (2 * Y)) (hg.const_mul c),
    intervalIntegral.integral_const_mul, hp, Real.norm_eq_abs,
    show 2 * Y - Y = Y by ring, abs_of_pos hy, div_mul_cancel₀ _ hy.ne'] at hb
  rw [dyadic_boundary F hF]
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

theorem cutoff_limit (F : ℝ → ℝ)
    (hF : ∀ a b, IntervalIntegrable (density F) volume a b)
    {c : ℝ} (hs : Tendsto (fun t => F t / t) atTop (𝓝 c)) :
    Tendsto (cutoff F) atTop (𝓝 (2 * Real.log 2 * c)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp hs (ε / 4) (by linarith))
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℝ)] with Y hY hy
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (cutoff_error F hF hy (δ := ε / 4) (by positivity) ?_)
    (by linarith)
  intro t ht
  simpa only [Real.dist_eq] using (hN t (hY.trans ht.1.le)).le

/-- Every linear main term is killed pointwise, independently of its coefficient. -/
theorem pointwise_limit (F : ℝ → ℝ) {c : ℝ}
    (hs : Tendsto (fun t => F t / t) atTop (𝓝 c)) :
    Tendsto (fun t => annihilator F t / t) atTop (𝓝 0) := by
  have h₂ : Tendsto (fun t : ℝ => 2 * t) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (0 : ℝ)] with t ht ht₀
    linarith
  have h := ((hs.comp h₂).sub hs).const_mul (2 : ℝ)
  rw [sub_self, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change 2 * (F (2 * t) / (2 * t) - F t / t) = annihilator F t / t
  unfold annihilator
  field_simp
  <;> ring

end AnnihilatorPNT

end
