import OddZeta.Uniform10r3.Spine.Sampling
import OddZeta.Uniform10r3.Spine.BilinearDerivative
import OddZeta.Uniform10r3.Spine.CauchyPoint

/-! Reduction from determinants of finite sums of Taylor coefficients
to one scalar estimate for each point and each sample determinant. -/
noncomputable section
namespace UniformOddZeta.Sampling
open Matrix
variable {k : ℕ} {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]

private theorem max_test (x : Ω → Fin k → ℂ) (hx : Continuous x) (c : Fin k → ℂ) :
    ∃ a : Ω, ∀ b : Ω, ‖c ⬝ᵥ x b‖ ≤ ‖c ⬝ᵥ x a‖ := by
  have hc : Continuous (fun w => ‖c ⬝ᵥ x w‖) := by
    unfold dotProduct
    fun_prop
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  exact ⟨a, isMaxOn_univ_iff.mp ha⟩

theorem finite_domination (N : ℕ) (A : ℕ → Fin k → Fin k → ℂ)
    (x y : Ω → Fin k → ℂ) (hx : Continuous x) (hy : Continuous y)
    (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m)
    (h : ∀ m < N, ∀ c d : Fin k → ℂ, ∃ w : Ω,
      ‖∑ i, ∑ j, (c i * d j) * A m i j‖ ≤ b m * ‖c ⬝ᵥ x w‖ * ‖d ⬝ᵥ y w‖) :
    Dominated (Matrix.of fun i j => ∑ m ∈ Finset.range N, A m i j)
      x y (∑ m ∈ Finset.range N, b m) := by
  intro c d
  obtain ⟨u,hu⟩ := max_test x hx c
  obtain ⟨v,hv⟩ := max_test y hy d
  refine ⟨u,v,?_⟩
  rw [bilinear_truncation, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro m hm
  obtain ⟨w,hw⟩ := h m (Finset.mem_range.mp hm) c d
  refine hw.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hu w) (hb m)) (hv w)
    (norm_nonneg _) (mul_nonneg (hb m) (norm_nonneg _)))

theorem bilinear_cauchy (h : ℕ) (z : ℂ) (R : ℝ) (hr : 0 < R)
    (f : Fin k → Fin k → ℂ → ℂ)
    (hf : ∀ i j, DifferentiableOn ℂ (f i j) (Metric.closedBall z R))
    (c d : Fin k → ℂ) :
    ∃ u : ℂ, ‖u‖ = R ∧
      ‖∑ i, ∑ j, (c i * d j) * (iteratedDeriv h (f i j) z / (h.factorial : ℂ))‖ ≤
        (R⁻¹)^h * ‖∑ i, ∑ j, (c i * d j) * f i j (z+u)‖ := by
  have hs : ∀ i j, ContDiffAt ℂ (↑h) (f i j) z :=
    fun i j => ((hf i j).analyticAt (Metric.closedBall_mem_nhds z hr)).contDiffAt
  rw [← bilinear_derivative f c d h z hs]
  apply cauchy_point h _ z R hr
  fun_prop

#print axioms UniformOddZeta.Sampling.bilinear_cauchy
#print axioms UniformOddZeta.Sampling.finite_domination
end UniformOddZeta.Sampling
