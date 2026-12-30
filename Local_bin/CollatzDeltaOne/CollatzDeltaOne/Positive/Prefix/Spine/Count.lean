import CollatzDeltaOne.Prefix

/-!
The count is taken below X+1 so that the last integer in the prefix is X.
An eventual integer lower bound is equivalent to positivity of an existing
limit of the shares.
-/
namespace CollatzDeltaOne.Positive.Prefix

open Filter Topology
set_option autoImplicit false

/-- Clear denominators before substituting the prefix count or a power of two. -/
theorem ratio_iff_mul (p q C X : ℕ) (hq : 0 < q) (hx : 0 < X) :
    (p : ℝ) / q ≤ (C : ℝ) / X ↔ p * X ≤ q * C := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hx' : 0 < (X : ℝ) := Nat.cast_pos.mpr hx
  rw [div_le_div_iff₀ hq' hx', mul_comm (C : ℝ) (q : ℝ),
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]

theorem count_iff {K X : ℕ} (hK : 0 < K) (hX : 0 < X) :
    X ≤ K * DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) ↔
      1 / (K : ℝ) ≤ share X := by
  have h := (ratio_iff_mul 1 K (DensityCounts.count hit (X+1)) X hK hX).symm
  rw [Nat.one_mul, Nat.cast_one] at h
  exact h

theorem eventual_count {δ : ℝ} (hd : 0 < δ) (ht : Tendsto share atTop (𝓝 δ)) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      X ≤ K * DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hk : 0 < (K : ℝ) := lt_trans (one_div_pos.mpr hd) hK
  have hk' : 0 < K := Nat.cast_pos.mp hk
  have hlt : 1 / (K : ℝ) < δ := by
    rw [div_lt_iff₀ hk, mul_comm]
    exact (div_lt_iff₀ hd).mp hK
  refine ⟨K, hk', ?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds hlt), eventually_gt_atTop (0 : ℕ)] with X hs hx
  have hs' : 1 / (K : ℝ) < share X := hs
  exact (count_iff hk' hx).mpr hs'.le

theorem positive_of_eventual_count {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ))
    (hc : ∃ K : ℕ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      X ≤ K * DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1)) :
    0 < δ := by
  obtain ⟨K, hK, h⟩ := hc
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hle : 1 / (K : ℝ) ≤ δ := by
    apply ge_of_tendsto ht
    filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with X hcX hX
    exact (count_iff hK hX).mp hcX
  exact (one_div_pos.mpr hk).trans_le hle

end CollatzDeltaOne.Positive.Prefix
