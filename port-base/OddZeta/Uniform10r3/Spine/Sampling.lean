import OddZeta.Uniform10r3.Spine.SampleMax
import OddZeta.Uniform10r3.Spine.SampleMatrix

/-! A bilinear comparison reduces the determinant bound to maximal samples. -/
noncomputable section
namespace UniformOddZeta.Sampling
open Matrix
variable {k : ℕ} {Ω : Type*}

theorem sample_det_square [TopologicalSpace Ω] [CompactSpace Ω]
    (A : Matrix (Fin k) (Fin k) ℂ) (x y : Ω → Fin k → ℂ) (B D : ℝ)
    (hx : Continuous x) (hy : Continuous y) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (h : Dominated A x y B)
    (hx2 : ∀ u, ‖(columns x u).det‖^2 ≤ D)
    (hy2 : ∀ u, ‖(columns y u).det‖^2 ≤ D) :
    ‖A.det‖ ≤ (k.factorial : ℝ) * B^k * D := by
  by_cases hn : A.det = 0
  · rw [hn, norm_zero]
    positivity
  obtain ⟨u,hu,hu'⟩ := exists_max_columns x hx (h.left_columns hn)
  obtain ⟨v,hv,hv'⟩ := exists_max_columns y hy (h.right_columns hn)
  have he (i j : Fin k) :
      ‖((columns x u)⁻¹ i) ⬝ᵥ (A *ᵥ ((columns y v)⁻¹ j))‖ ≤ B := by
    obtain ⟨a,b,he⟩ := h ((columns x u)⁻¹ i) ((columns y v)⁻¹ j)
    exact he.trans ((mul_le_of_le_one_right (by positivity) (hv' j b)).trans
      (mul_le_of_le_one_right hb (hu' i a)))
  refine (sample_det_bound A (columns x u) (columns y v) B hb hu hv he).trans ?_
  rw [mul_assoc ((k.factorial:ℝ) * B^k)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith only [hx2 u, hy2 v, sq_nonneg (‖(columns x u).det‖ - ‖(columns y v).det‖)]

#print axioms UniformOddZeta.Sampling.sample_det_square
end UniformOddZeta.Sampling
