import Spine.Separated

/-! Any remaining obstruction has a nonzero coefficient at a bounded
frequency above the first. The bound depends only on the mass fraction. -/

namespace SteklovOdd

theorem remainder_low_frequency {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (v : ℕ → ℝ)
    {N : ℕ} (h : ¬ LightRemainder t v N) :
    ∃ i ∈ Finset.range N, 0 < i ∧ v i ≠ 0 ∧
      tailAllowance t * ((i+1 : ℕ) : ℝ) < 1 ∧
      (firstCoupling t)^2 * ((i+1 : ℕ) : ℝ) < 3 * (1 - cosineFraction t) := by
  by_contra hn
  apply h
  apply lightRemainder_of_support ht
  intro i hi hp hv
  apply le_of_not_gt
  intro hb
  refine hn ⟨i, hi, hp, hv, hb, ?_⟩
  have hu := sub_pos.mpr (cosineFraction_bounds ht).2
  rw [tailAllowance, div_mul_eq_mul_div, div_lt_iff₀ hu, one_mul] at hb
  have he : (firstCoupling t)^2 / 3 ≤ oddCosRecip t - cosineFraction t := by
    linarith only [cosineFraction_gain ht]
  linarith only [hb, mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg (i+1) : 0 ≤ ((i+1 : ℕ) : ℝ))]

theorem lightRemainder_of_gap {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (v : ℕ → ℝ) (N : ℕ)
    (h : ∀ i ∈ Finset.range N, 0 < i →
      (firstCoupling t)^2 * ((i+1 : ℕ) : ℝ) < 3 * (1 - cosineFraction t) → v i = 0) :
    LightRemainder t v N := by
  by_contra hc
  obtain ⟨i,hi,hp,hv,_,hb⟩ := remainder_low_frequency ht v hc
  exact hv (h i hi hp hb)

end SteklovOdd
