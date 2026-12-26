import Spine.HalfScreen

/-! Separate an initial block from all higher cosine frequencies. -/

namespace SteklovOdd

noncomputable def afterModes (v : ℕ → ℝ) (M i : ℕ) : ℝ :=
  if i < M then 0 else v i

private theorem series_blocks (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N)
    (g : ℕ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) :
    (∑ i ∈ Finset.range N, g i (v i)) =
      (∑ i ∈ Finset.range M, g i (v i)) + ∑ i ∈ Finset.range N, g i (afterModes v M i) := by
  let f (i : ℕ) := if i < M then g i (v i) else 0
  have he : (∑ i ∈ Finset.range M, g i (v i)) = ∑ i ∈ Finset.range N, f i := by
    calc
      _ = ∑ i ∈ Finset.range M, f i := by
        exact Finset.sum_congr rfl fun i hi => (if_pos (Finset.mem_range.mp hi)).symm
      _ = _ := Finset.sum_subset (Finset.range_mono hm)
        (fun i _ hi => if_neg (fun h => hi (Finset.mem_range.mpr h)))
  rw [he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : i < M <;> simp [f, afterModes, h, hg]

theorem halfSeries_blocks (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N) (x : ℝ) :
    halfSeries v N x = halfSeries v M x + halfSeries (afterModes v M) N x :=
  series_blocks v hm (fun i a => a * Real.cos (((i+1 : ℕ) : ℝ) * x)) (by simp)

theorem halfCost_blocks (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N) :
    halfCost v N = halfCost v M + halfCost (afterModes v M) N := by
  unfold halfCost
  rw [series_blocks v hm (fun i a => ((i+1 : ℕ) : ℝ) * a^2) (by simp), mul_add]

theorem halfNormSq_blocks (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N) :
    halfNormSq v N = halfNormSq v M + halfNormSq (afterModes v M) N := by
  unfold halfNormSq
  rw [series_blocks v hm (fun _ a => a^2) (by simp), mul_add]

theorem halfNormSq_after (v : ℕ → ℝ) (M N : ℕ) :
    ((M+1 : ℕ) : ℝ) * halfNormSq (afterModes v M) N ≤ halfCost (afterModes v M) N := by
  unfold halfNormSq halfCost
  rw [mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) Real.pi_div_two_pos.le
  intro i _
  by_cases h : i < M
  · simp [afterModes, h]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg _)

end SteklovOdd
