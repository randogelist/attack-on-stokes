import Spine.ExcessSlope
import Spine.UpperSum

/-! No quadrature limit is required when using a sample as an upper
bound. Increasing the mesh size makes the overestimate arbitrarily small. -/

namespace SteklovOdd

noncomputable def sampledExcess (v : ℕ → ℝ) (N : ℕ) (t d q : ℝ) (n : ℕ) : ℝ :=
  q * (Real.pi * t) + upperSum (fun x => max ((halfSeries v N x - d)^2 - q) 0)
    (excessSlope v N d) n

theorem sampledExcess_bounds (v : ℕ → ℝ) (N : ℕ) (t d q : ℝ) {n : ℕ} (hn : 0 < n) :
    excessCost (halfSeries v N) t d q ≤ sampledExcess v N t d q n ∧
      sampledExcess v N t d q n ≤ excessCost (halfSeries v N) t d q +
        2 * Real.pi * excessSlope v N d * (Real.pi / n) := by
  have hf : Continuous (fun x => max ((halfSeries v N x - d)^2 - q) 0) :=
    ((((continuous_halfSeries v N).sub continuous_const).pow 2).sub continuous_const).max
      continuous_const
  obtain ⟨hl, hu⟩ := upperSum_bounds hf (excessSlope_nonneg v N d)
    (excessSlope_bound v N d q) hn
  unfold sampledExcess excessCost
  rw [add_assoc (q * (Real.pi * t)) _ (2 * Real.pi * excessSlope v N d * (Real.pi / n))]
  exact ⟨add_le_add le_rfl hl, add_le_add le_rfl hu⟩

theorem exists_sampledExcess (v : ℕ → ℝ) (N : ℕ) (t d q : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ sampledExcess v N t d q n < excessCost (halfSeries v N) t d q + δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (2 * Real.pi * excessSlope v N d * Real.pi / δ))
  obtain ⟨hp, he⟩ := max_lt_iff.mp hn
  have h : 0 < n := Nat.cast_pos.mp hp
  refine ⟨n, h, (sampledExcess_bounds v N t d q h).2.trans_lt (add_lt_add_of_le_of_lt le_rfl ?_)⟩
  rw [← mul_div_assoc, div_lt_iff₀ hp, mul_comm δ]
  exact (div_lt_iff₀ hδ).mp he

end SteklovOdd
