import Spine.BlockSquare
import Spine.BlockOrthogonal

/-! The unweighted orthogonality identity pays for the mixed term in
the square majorant. A tail with norm-to-cost ratio p raises a rate A
to A + (1-A)p. -/

namespace SteklovOdd

theorem block_budget {A p : ℝ} (ha : 0 < A) (hp : 0 < p) (e z : ℝ) :
    blockFactor A p * (A * e) + blockRate A p / p * (p^2 * e + p * z) =
      blockRate A p * (e+z) := by
  calc
    _ = blockFactor A p * A * e + (blockRate A p / p * p) * (p * e + z) := by ring
    _ = _ := by
      rw [blockFactor, div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hp.ne']
      ring

theorem excessCost_blocks (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N) {t A p q : ℝ}
    (ha : 0 < A) (hp : 0 < p) (hu : p ≤ 1)
    (hhead : excessCost (halfSeries v M) t 0 q ≤ A * halfCost v M)
    (htail : halfNormSq (afterModes v M) N ≤ p * halfCost (afterModes v M) N) :
    excessCost (halfSeries v N) t 0 (blockFactor A p * q) ≤
      blockRate A p * halfCost v N := by
  have hh := excessCost_block ha hp hu (continuous_halfSeries v M)
    (continuous_halfSeries (afterModes v M) N) t q
  rw [halfSeries_block_sq v hm] at hh
  have hs : halfSeries v N = fun x => halfSeries v M x + halfSeries (afterModes v M) N x :=
    funext (halfSeries_blocks v hm)
  rw [hs, halfCost_blocks v hm, ← block_budget ha hp]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hhead (blockFactor_nonneg ha hp hu))
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (halfNormSq_le_cost v M) (sq_nonneg _)) htail)
      (div_nonneg (blockRate_pos ha hp hu).le hp.le)))

end SteklovOdd
