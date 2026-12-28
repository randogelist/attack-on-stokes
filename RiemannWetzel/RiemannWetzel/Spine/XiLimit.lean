import RiemannWetzel.Spine.XiCut
import RiemannWetzel.Spine.DiscLog

/-!
For |z| = 2R every factor removed at radius R has norm at least one.
The maximum modulus bound on the resulting entire quotient therefore
costs no estimate of the number of zeros. The logarithm on the smaller
disk has zero linear term, so a bound of order R log R suffices.
-/
noncomputable section
namespace RiemannWetzel.XiZeros
open Filter Set Metric
open scoped Topology Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem poly_outer {R : ℝ} (hr : 0 < R) {z : ℂ} (hz : ‖z‖ = 2*R) :
    1 ≤ ‖poly R z‖ := by
  rw [poly, sectionProd, norm_prod]
  apply Finset.one_le_prod
  intro i hi
  have hw := mem_cut.mp hi
  have hp := norm_pos_iff.mpr (w_ne i)
  have hl : 2 ≤ ‖z^2 / (w i)^2‖ := by
    rw [norm_div, norm_pow, norm_pow, hz, le_div_iff₀ (sq_pos_of_pos hp)]
    nlinarith [(sq_le_sq₀ hp.le hr.le).mpr hw]
  have hu := norm_sub_norm_le (z^2 / (w i)^2) (1 : ℂ)
  rw [norm_one, norm_sub_rev] at hu
  exact (show 1 ≤ ‖z^2 / (w i)^2‖ - 1 by linarith).trans hu

theorem outer_bound {R : ℝ} (hr : 0 < R) {z : ℂ} (hz : ‖z‖ = 2*R) :
    ‖residual R z‖ ≤ maxCircle xi (2*R) := by
  have hb : BddAbove ((fun u : ℂ => ‖xi u‖) '' sphere half (2*R)) :=
    ((isCompact_sphere half (2*R)).image xi_differentiable.continuous.norm).bddAbove
  have hm : half + z ∈ sphere half (2*R) := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, hz]
  have he : residual R z * poly R z = xi (half + z) := congrFun (residual_fact R) z
  calc
    ‖residual R z‖ ≤ ‖residual R z‖ * ‖poly R z‖ :=
      le_mul_of_one_le_right (norm_nonneg _) (poly_outer hr hz)
    _ = ‖xi (half + z)‖ := by rw [← norm_mul, he]
    _ ≤ maxCircle xi (2*R) := le_csSup hb ⟨_, hm, rfl⟩

theorem inner_bound {R : ℝ} (hr : 0 < R) {z : ℂ} (hz : ‖z‖ < R) :
    ‖residual R z‖ ≤ maxCircle xi (2*R) := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0 : ℂ)) (r := 2*R)) (residual_diff R).diffContOnCl ?_ ?_
  · intro u hu
    have hc : u ∈ closedBall (0 : ℂ) (2*R) :=
      closure_minimal ball_subset_closedBall isClosed_closedBall hu.1
    have hn : u ∉ ball (0 : ℂ) (2*R) := by
      intro h
      exact hu.2 (by rw [isOpen_ball.interior_eq]; exact h)
    rw [mem_closedBall, dist_zero_right] at hc
    rw [mem_ball, dist_zero_right] at hn
    exact outer_bound hr (le_antisymm hc (le_of_not_gt hn))
  · exact subset_closure (mem_ball_zero_iff.mpr (by linarith : ‖z‖ < 2*R))

theorem residual_tendsto (z : ℂ) :
    Tendsto (fun R => residual R z) atTop (𝓝 (xi half)) := by
  obtain ⟨C,hC,hgrow⟩ := xi_circle_growth xi_ray_growth
  let K := Real.log 2 + 2*C + |Real.log ‖xi half‖|
  have hK : 0 < K := by
    unfold K
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  let M := fun R : ℝ => R * (Real.log R + K)
  refine DiscLog.residual_limit residual (xi half) xi_half_ne residual_an residual_zero
    residual_deriv_zero (fun _ _ h => residual_ne h.le) M ?_ ?_ ?_ z
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact mul_pos (zero_lt_one.trans_le hR) (add_pos_of_nonneg_of_pos (Real.log_nonneg hR) hK)
  · have h2 : Tendsto (fun R : ℝ => 2 * R) atTop atTop := by
      refine tendsto_atTop.2 fun u => ?_
      filter_upwards [eventually_ge_atTop (u/2)] with R hR
      linarith
    filter_upwards [eventually_ge_atTop (1 : ℝ), h2.eventually hgrow] with R hR hg
    intro u hu
    have hr := zero_lt_one.trans_le hR
    have hi := Real.log_le_log (norm_pos_iff.mpr (residual_ne hu.le)) (inner_bound hr hu)
    have h := (abs_le.mp hg).2
    change Real.log (maxCircle xi (2*R)) - 2*R/2 * Real.log (2*R) ≤ C * (2*R) at h
    rw [Real.log_mul (by norm_num) hr.ne'] at h
    have hn := (neg_le_abs (Real.log ‖xi half‖)).trans
      (le_mul_of_one_le_left (abs_nonneg _) hR)
    unfold M K
    linarith
  · have h1 : Tendsto (fun R : ℝ => Real.log R / R) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 : Tendsto (fun R : ℝ => K / R) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).const_mul K
    have h : Tendsto (fun R => Real.log R / R + K / R) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hr
    unfold M
    field_simp <;> ring

theorem cut_limit (z : ℂ) :
    Tendsto (fun R => poly R z) atTop (𝓝 (centered z / xi half)) := by
  have h : Tendsto (fun R => centered z / residual R z) atTop (𝓝 (centered z / xi half)) :=
    tendsto_const_nhds.div (residual_tendsto z) xi_half_ne
  apply h.congr'
  filter_upwards [eventually_ge_atTop ‖z‖] with R hr
  apply (div_eq_iff (residual_ne hr)).mpr
  rw [mul_comm]
  exact (congrFun (residual_fact R) z).symm

end RiemannWetzel.XiZeros
end
