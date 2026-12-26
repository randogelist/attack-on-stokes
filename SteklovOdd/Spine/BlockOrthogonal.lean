import Spine.SeriesRemainder

/-! Rescaling the initial block of a cosine series leaves the higher
coefficients unchanged. The two blocks contribute separate squared norms. -/

namespace SteklovOdd

theorem halfSeries_block_sq (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N) (p : ℝ) :
    (∫ x in (0 : ℝ)..Real.pi,
      (p * halfSeries v M x + halfSeries (afterModes v M) N x) ^ 2) =
      p ^ 2 * halfNormSq v M + halfNormSq (afterModes v M) N := by
  let w (i : ℕ) := if i < M then p * v i else v i
  have ha : afterModes w M = afterModes v M := by
    funext i
    by_cases h : i < M <;> simp [afterModes, w, h]
  have hl (x : ℝ) : halfSeries w M x = p * halfSeries v M x := by
    unfold halfSeries
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [w, if_pos (Finset.mem_range.mp hi), mul_assoc]
  have he (x : ℝ) : p * halfSeries v M x + halfSeries (afterModes v M) N x =
      halfSeries w N x := by
    rw [halfSeries_blocks w hm, ha, hl]
  have hs : (∑ i ∈ Finset.range M, (w i) ^ 2) =
      p ^ 2 * ∑ i ∈ Finset.range M, (v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [w, if_pos (Finset.mem_range.mp hi), mul_pow]
  have hc : halfNormSq w M = p ^ 2 * halfNormSq v M := by
    unfold halfNormSq
    rw [hs, mul_left_comm (Real.pi / 2) (p ^ 2)]
  simp only [he]
  rw [halfSeries_sq]
  change halfNormSq w N = _
  rw [halfNormSq_blocks w hm, ha, hc]

theorem halfNormSq_le_cost (v : ℕ → ℝ) (N : ℕ) : halfNormSq v N ≤ halfCost v N := by
  unfold halfNormSq halfCost
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) Real.pi_div_two_pos.le
  intro i _
  exact le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr (Nat.succ_pos i))

end SteklovOdd
