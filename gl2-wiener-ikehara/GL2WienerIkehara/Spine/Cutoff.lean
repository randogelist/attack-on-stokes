import GL2WienerIkehara.Spine.Coefficients

/-! The integer sum is over indices strictly below N. Shifting the
coefficients by one therefore requires N = floor X + 1, even at a jump. -/

set_option autoImplicit false
noncomputable section

namespace GL2WienerIkehara
open GL2Improvement.Boundary Filter
open scoped Topology

theorem shifted_cumsum (c : ℕ → ℝ) (n : ℕ) :
    cumsum (shifted c) (n + 1) = ∑ j ∈ Finset.range n, c j := by
  rw [cumsum, Finset.sum_range_succ']
  simp only [shifted, add_zero]

private def cutoffIndex (X : ℝ) : ℕ := ⌊X⌋₊ + 1

private theorem cutoffIndex_tendsto : Tendsto cutoffIndex atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n : ℝ)] with X hX
  exact (Nat.le_floor hX).trans (Nat.le_succ _)

private theorem cutoffRatio :
    Tendsto (fun X : ℝ => (cutoffIndex X : ℝ) / X) atTop (𝓝 1) := by
  have hi : Tendsto (fun X : ℝ => X⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hu : Tendsto (fun X : ℝ => 1 + 1 / X) atTop (𝓝 1) := by
    simpa only [one_div, add_zero] using hi.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    apply (le_div_iff₀ hX).mpr
    rw [one_mul, cutoffIndex, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one X).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    apply (div_le_iff₀ hX).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hX.ne', cutoffIndex, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le hX.le) le_rfl

/-- Convert the discrete mean for the shifted sequence to the original real cutoff. -/
theorem transfer {c : ℕ → ℝ} {m : ℝ}
    (h : Tendsto (fun N : ℕ => cumsum (shifted c) N / (N : ℝ)) atTop (𝓝 m)) :
    Tendsto (partialMean c) atTop (𝓝 m) := by
  have ht := (h.comp cutoffIndex_tendsto).mul cutoffRatio
  rw [mul_one] at ht
  apply ht.congr'
  refine Eventually.of_forall fun X => ?_
  change cumsum (shifted c) (cutoffIndex X) / (cutoffIndex X : ℝ) *
    ((cutoffIndex X : ℝ) / X) = partialMean c X
  have hp : (cutoffIndex X : ℝ) ≠ 0 := by
    unfold cutoffIndex
    positivity
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp, cutoffIndex, shifted_cumsum, partialMean]

end GL2WienerIkehara
end
