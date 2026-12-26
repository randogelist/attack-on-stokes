import Spine.ScaleExpansion
import Spine.ScaleWeights
import Spine.ScaleGap
import Spine.FeatureMap
import Spine.BandMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A Euclidean feature map for the finite folded cosine kernels. -/

namespace SteklovOdd

noncomputable def scaleFeature (N : ℕ) : C(ℝ, EuclideanSpace ℝ (Fin N)) := by
  let f (s : ℝ) (i : Fin N) :=
    Real.sqrt (2 * scaleWeight N i.val) * Real.cos (((2 * i.val + 1 : ℕ) : ℝ) * s)
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  exact ⟨fun s => WithLp.toLp 2 (f s),
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin N => ℝ)).comp hf⟩

theorem scaleFeature_apply (N : ℕ) (s : ℝ) (i : Fin N) :
    scaleFeature N s i =
      Real.sqrt (2 * scaleWeight N i.val) * Real.cos (((2 * i.val + 1 : ℕ) : ℝ) * s) := rfl

theorem scaleFeature_eval {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    inner ℝ c (scaleFeature N s) = ∑ i : Fin N,
      c i * Real.sqrt (2 * scaleWeight N i.val) * Real.cos (((2 * i.val + 1 : ℕ) : ℝ) * s) := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply, scaleFeature_apply, mul_assoc]

private theorem scaleFeature_term {w : ℝ} (hw : 0 ≤ w) (n a x y : ℝ) :
    Real.sqrt (2 * w) * Real.cos (n * (a * x)) * Real.sqrt (2 * w) * Real.cos (n * (a * y)) =
      w * Real.cos (n * (a * |x - y|)) + w * Real.cos (n * (a * |x + y|)) := by
  have he (z : ℝ) : Real.cos (n * (a * |z|)) = Real.cos (n * (a * z)) := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, mul_neg, Real.cos_neg]
  calc
    _ = Real.sqrt (2 * w) ^ 2 * Real.cos (n * (a * x)) * Real.cos (n * (a * y)) := by ring
    _ = _ := by
      rw [Real.sq_sqrt (mul_nonneg zero_lt_two.le hw), he, he, mul_sub a x y, mul_add a x y,
        mul_sub n, mul_add n, Real.cos_sub, Real.cos_add]
      ring

theorem scaleFeature_gram (N : ℕ) (t x y : ℝ) :
    inner ℝ (scaleFeature N (Real.pi * t / 2 * x)) (scaleFeature N (Real.pi * t / 2 * y)) =
      scaleFold N t |x - y| + scaleFold N t |x + y| := by
  rw [scaleFeature_eval]
  simp only [scaleFeature_apply, scaleFold, scaleKernel_expansion]
  rw [← Finset.sum_add_distrib, Finset.sum_range]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact scaleFeature_term (scaleWeight_nonneg N i.val) _ _ _ _

end SteklovOdd
