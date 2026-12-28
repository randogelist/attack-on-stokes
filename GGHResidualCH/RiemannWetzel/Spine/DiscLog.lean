import Mathlib

/-! A logarithm estimate on a disk for a function with vanishing first derivative. -/
noncomputable section
namespace RiemannWetzel.DiscLog
open Filter Set Metric
open scoped Topology Asymptotics
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Integrate the logarithmic derivative on the disk, fixing L(0) = 0. -/
theorem primitive {q : ℂ → ℂ} {R : ℝ} (hr : 0 < R)
    (ha : ∀ z, AnalyticAt ℂ q z) (hn : ∀ z ∈ ball (0 : ℂ) R, q z ≠ 0)
    (hd : deriv q 0 = 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 R) ∧ L 0 = 0 ∧ HasDerivAt L 0 0 ∧
      ∀ z ∈ ball (0 : ℂ) R, q z = q 0 * Complex.exp (L z) := by
  have hb : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hr
  have hg : DifferentiableOn ℂ (deriv q / q) (ball (0 : ℂ) R) := by
    intro z hz
    exact ((ha z).deriv.div (ha z) (hn z hz)).differentiableAt.differentiableWithinAt
  obtain ⟨L,hL0,hL⟩ := hg.isExactOn_ball.with_val_at 0 0
  refine ⟨L, fun z hz => (hL z hz).differentiableAt.differentiableWithinAt,
    hL0, by simpa [hd] using hL 0 hb, ?_⟩
  let F : ℂ → ℂ := fun z => q z * Complex.exp (-L z)
  have hF (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : HasDerivAt F 0 z := by
    have d := (ha z).differentiableAt.hasDerivAt.mul (hL z hz).neg.cexp
    have e : deriv q z * Complex.exp (-L z) +
        q z * (Complex.exp (-L z) * (-((deriv q / q) z))) = 0 := by
      rw [Pi.div_apply]
      field_simp [hn z hz] <;> ring
    exact d.congr_deriv e
  intro z hz
  have he : F z = F 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected
    (show DifferentiableOn ℂ F (ball 0 R) from
      fun t ht => (hF t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hF t ht).deriv) hz hb
  unfold F at he
  rw [hL0, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg, ← div_eq_mul_inv] at he
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp he

/-- Borel–Carathéodory on the large disk and quadratic Schwarz on its inner half. -/
theorem quadratic {L : ℂ → ℂ} {R M : ℝ} (hr : 0 < R) (hm : 0 < M)
    (ha : DifferentiableOn ℂ L (ball 0 R)) (h0 : L 0 = 0)
    (hd : HasDerivAt L 0 0) (hu : ∀ z ∈ ball (0 : ℂ) R, (L z).re ≤ M)
    {z : ℂ} (hz : ‖z‖ < R/2) :
    ‖L z‖ ≤ 2*M * (‖z‖ / (R/2))^2 := by
  have hsub : ball (0 : ℂ) (R/2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hmaps : MapsTo L (ball (0 : ℂ) (R/2)) (closedBall (L 0) (2*M)) := by
    intro u hu'
    rw [mem_closedBall, h0, dist_zero_right]
    have hn := mem_ball_zero_iff.mp hu'
    have h := Complex.borelCaratheodory_zero hm ha
      (fun t ht => hu t ht) hr (hsub hu') h0
    exact h.trans ((div_le_iff₀ (by linarith : 0 < R - ‖u‖)).mpr
      (mul_le_mul_of_nonneg_left (show ‖u‖ ≤ R - ‖u‖ by linarith)
        (show 0 ≤ 2*M by positivity)))
  have hs : (fun t : ℂ => L t - L 0) =o[𝓝 (0 : ℂ)] (fun t => ‖t - 0‖ ^ (1 : ℕ)) := by
    simpa only [smul_zero, sub_zero, pow_one] using hd.isLittleO.norm_right
  have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
    (ha.mono hsub) hmaps hs (mem_ball_zero_iff.mpr hz)
  simpa only [h0, dist_zero_right] using h

/-- Choose a single normalized branch on each large disk. -/
theorem residual_limit (q : ℝ → ℂ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (ha : ∀ R z, AnalyticAt ℂ (q R) z) (h0 : ∀ R, q R 0 = c)
    (hd : ∀ R, deriv (q R) 0 = 0)
    (hn : ∀ R z, ‖z‖ < R → q R z ≠ 0)
    (M : ℝ → ℝ) (hm : ∀ᶠ R in atTop, 0 < M R)
    (hu : ∀ᶠ R in atTop, ∀ z : ℂ, ‖z‖ < R → Real.log ‖q R z‖ - Real.log ‖c‖ ≤ M R)
    (hl : Tendsto (fun R => M R / R^2) atTop (𝓝 0)) (z : ℂ) :
    Tendsto (fun R => q R z) atTop (𝓝 c) := by
  have pick (R : ℝ) : ∃ L : ℂ → ℂ, 0 < R →
      DifferentiableOn ℂ L (ball 0 R) ∧ L 0 = 0 ∧ HasDerivAt L 0 0 ∧
      ∀ u ∈ ball (0 : ℂ) R, q R u = c * Complex.exp (L u) := by
    by_cases h : 0 < R
    · obtain ⟨L,ha',h',hd',he⟩ := primitive h (ha R)
        (fun u hu => hn R u (mem_ball_zero_iff.mp hu)) (hd R)
      rw [h0 R] at he
      exact ⟨L, fun _ => ⟨ha',h',hd',he⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose L hL using pick
  have ht : Tendsto (fun R => L R z) atTop (𝓝 0) := by
    have hv : Tendsto (fun R => (8*‖z‖^2) * (M R / R^2)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hl.const_mul (8*‖z‖^2)
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [eventually_gt_atTop (2 * ‖z‖), hm, hu] with R hr hmR hUR
    have hR : 0 < R := by linarith [norm_nonneg z]
    obtain ⟨hA,hZ,hD,hE⟩ := hL R hR
    have hbound (u : ℂ) (h : u ∈ ball (0 : ℂ) R) : (L R u).re ≤ M R := by
      have hh := hUR u (mem_ball_zero_iff.mp h)
      rw [hE u h, norm_mul, Complex.norm_exp, Real.log_mul (norm_ne_zero_iff.mpr hc)
        (Real.exp_pos _).ne', Real.log_exp] at hh
      linarith
    refine (quadratic hR hmR hA hZ hD hbound (show ‖z‖ < R/2 by linarith)).trans_eq ?_
    field_simp <;> ring
  have hlim : Tendsto (fun R => c * Complex.exp (L R z)) atTop (𝓝 c) := by
    simpa only [Function.comp_def, Complex.exp_zero, mul_one] using
      ((Complex.continuous_exp.tendsto 0).comp ht).const_mul c
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop ‖z‖] with R hr
  exact ((hL R ((norm_nonneg _).trans_lt hr)).2.2.2 z (mem_ball_zero_iff.mpr hr)).symm

end RiemannWetzel.DiscLog
end
