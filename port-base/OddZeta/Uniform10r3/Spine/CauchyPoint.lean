import Mathlib

/-! A single point on the Cauchy circle controls the normalized coefficient. -/
noncomputable section
namespace UniformOddZeta.Sampling

theorem cauchy_point (h : ℕ) (f : ℂ → ℂ) (z : ℂ) (R : ℝ) (hr : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z R)) :
    ∃ u : ℂ, ‖u‖ = R ∧
      ‖iteratedDeriv h f z / (h.factorial : ℂ)‖ ≤ (R⁻¹) ^ h * ‖f (z + u)‖ := by
  have hne : (Metric.sphere z R).Nonempty := by
    refine ⟨z + (R : ℂ), ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hcont : ContinuousOn (fun w => ‖f w‖) (Metric.sphere z R) :=
    hf.continuousOn.norm.mono Metric.sphere_subset_closedBall
  obtain ⟨w, hw, hmax⟩ := (isCompact_sphere z R).exists_isMaxOn hne hcont
  have hbound : ∀ x ∈ Metric.sphere z R, ‖f x‖ ≤ ‖f w‖ :=
    fun _ hx => hmax hx
  have hdiff : DiffContOnCl ℂ f (Metric.ball z R) := hf.diffContOnCl_ball Set.Subset.rfl
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le h hr hdiff hbound
  have hfac : 0 < (h.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos h
  refine ⟨w - z, ?_, ?_⟩
  · rw [← dist_eq_norm]
    exact Metric.mem_sphere.mp hw
  · rw [show z + (w - z) = w by abel, norm_div, Complex.norm_natCast]
    calc
      _ ≤ ((h.factorial : ℝ) * ‖f w‖ / R ^ h) / (h.factorial : ℝ) :=
        div_le_div_of_nonneg_right hder hfac.le
      _ = _ := by rw [inv_pow]; field_simp <;> ring

end UniformOddZeta.Sampling
