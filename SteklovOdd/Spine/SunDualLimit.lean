import Spine.SunDualAbel

/-! The radial quadratic bound passes to the singular potential.
Uniform convergence gives an integrable majorant on the selected set. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem sun_dual_abel {E : Set ℝ} {g : ℝ → ℝ} {k : ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (hg : MemLp g 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi))))
    (hk : 0 < k)
    (hp : ∀ p : TrigPoly, Real.pi * (∫ x in E, g x * trigEval p x)^2 ≤ k * dirichletEnergy p) :
    (∫ x in E, g x * ∫ y in E, sunK (x-y) * g y) ≤ k := by
  let F (r x : ℝ) := ∫ y in E, sunKrad r (x-y) * g y
  let P (x : ℝ) := ∫ y in E, sunK (x-y) * g y
  have hi : IntegrableOn g (Ico (0:ℝ) (2*Real.pi)) := hg.integrable one_le_two
  have he : IntegrableOn g E := hi.mono_set hs
  have hc : Continuous P := sunK_integral_continuous hs hg
  have hP : MemLp P 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi))) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hj : IntegrableOn (fun x => g x * P x) (Ico (0:ℝ) (2*Real.pi)) :=
    hg.integrable_mul hP
  have hd : IntegrableOn (fun x => |g x * P x| + |g x|) E :=
    (Integrable.abs (hj.mono_set hs)).add (Integrable.abs he)
  have hr : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hu : TendstoUniformly F P (𝓝[<] (1:ℝ)) := sunKrad_uniform hs hg
  have ht : Tendsto (fun r => ∫ x in E, g x * F r x) (𝓝[<] (1:ℝ))
      (𝓝 (∫ x in E, g x * P x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hd ?_
    · filter_upwards [hr] with r hr'
      exact (sun_dual_abel_rad he hk hp hr').1.aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformly_iff.mp hu 1 one_pos] with r h
      apply Eventually.of_forall
      intro x
      have hb : dist (P x) (F r x) < 1 := h x
      rw [Real.dist_eq, abs_lt] at hb
      have hF : |F r x| ≤ |P x| + 1 := abs_le.mpr
        ⟨by linarith only [hb.2, neg_le_abs (P x)], by linarith only [hb.1, le_abs_self (P x)]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left hF (abs_nonneg (g x))).trans_eq (by ring)
    · exact Eventually.of_forall fun x => (hu.tendsto_at x).const_mul (g x)
  exact le_of_tendsto ht (hr.mono fun _ hr' => (sun_dual_abel_rad he hk hp hr').2)

#print axioms sun_dual_abel

end SteklovOdd
