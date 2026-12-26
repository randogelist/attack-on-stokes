import Spine.OddHarmonic

/-! Blocking odd reciprocals into groups of equal size yields a polynomial
cutoff for comparison with the ordinary harmonic sum. -/

namespace SteklovOdd

noncomputable def harmonicSum (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, 1 / ((i + 1 : ℕ) : ℝ)

private theorem oddHarmonic_block {A : ℕ} (hA : 0 < A) (B : ℕ) :
    oddHarmonic (A * B) + (1 / ((B + 1 : ℕ) : ℝ)) / 2 ≤ oddHarmonic (A * (B + 1)) := by
  have hA' : 0 < (A : ℝ) := Nat.cast_pos.mpr hA
  have hsum : (∑ _i ∈ Finset.range A, (1 : ℝ) / ((((B + 1 : ℕ) : ℝ) * 2) * (A : ℝ))) =
      (1 / ((B + 1 : ℕ) : ℝ)) / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      div_mul_eq_div_div, mul_div_cancel₀ _ hA'.ne', div_mul_eq_div_div]
  unfold oddHarmonic
  rw [Nat.mul_succ, Finset.sum_range_add]
  refine add_le_add le_rfl ?_
  rw [← hsum]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hidx : 2 * (A * B + i) + 1 ≤ (B + 1) * 2 * A := by
    rw [show (B + 1) * 2 * A = 2 * (A * B + A) by ring]
    omega
  apply one_div_le_one_div_of_le
  · exact Nat.cast_pos.mpr (Nat.succ_pos _)
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_le.mpr hidx :
        ((2 * (A * B + i) + 1 : ℕ) : ℝ) ≤ (((B + 1) * 2 * A : ℕ) : ℝ))

theorem oddHarmonic_product {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    oddHarmonic A + (harmonicSum B - 1) / 2 ≤ oddHarmonic (A * B) := by
  change 1 ≤ B at hB
  induction B, hB using Nat.le_induction with
  | base => simp [harmonicSum]
  | succ B _ ih =>
    have hs : harmonicSum (B + 1) = harmonicSum B + 1 / ((B + 1 : ℕ) : ℝ) := by
      unfold harmonicSum
      rw [Finset.sum_range_succ]
    rw [hs]
    linarith only [ih, oddHarmonic_block hA B]

private theorem harmonicSum_double {N : ℕ} (hN : 0 < N) :
    harmonicSum N + 1 / 2 ≤ harmonicSum (2 * N) := by
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : (∑ _i ∈ Finset.range N, (1 : ℝ) / (2 * (N : ℝ))) = 1 / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      div_mul_eq_div_div, mul_div_cancel₀ _ hN'.ne']
  unfold harmonicSum
  rw [two_mul N, Finset.sum_range_add]
  refine add_le_add le_rfl ?_
  rw [← hsum]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hidx : N + i + 1 ≤ 2 * N := by omega
  apply one_div_le_one_div_of_le
  · exact Nat.cast_pos.mpr (Nat.succ_pos _)
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_le.mpr hidx : ((N + i + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ))

theorem oddHarmonic_cube {N : ℕ} (hN : 0 < N) :
    4 * harmonicSum N ≤ 3 * oddHarmonic ((2 * N) ^ 3) := by
  let K := 2 * N
  have hK : 0 < K := Nat.mul_pos (by decide : 0 < 2) hN
  have h₁ := oddHarmonic_product Nat.one_pos hK
  rw [one_mul, show oddHarmonic 1 = 1 by simp [oddHarmonic]] at h₁
  have h₂ := oddHarmonic_product hK hK
  have h₃ := oddHarmonic_product (Nat.mul_pos hK hK) hK
  have hd : harmonicSum N + 1 / 2 ≤ harmonicSum K := harmonicSum_double hN
  have hn : 0 ≤ harmonicSum N := by
    unfold harmonicSum
    exact Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  change 4 * harmonicSum N ≤ 3 * oddHarmonic (K ^ 3)
  rw [show K ^ 3 = K * K * K by ring]
  linarith only [h₁, h₂, h₃, hd, hn]

end SteklovOdd
