import Spine.OddTail

/-! Each doubling of a nonempty prefix adds at least one quarter
to the sum of the reciprocals of the positive odd frequencies. -/

namespace SteklovOdd

noncomputable def oddHarmonic (K : ℕ) : ℝ :=
  ∑ i ∈ Finset.range K, 1 / ((2 * i + 1 : ℕ) : ℝ)

private theorem oddHarmonic_double {n : ℕ} (hn : 0 < n) :
    oddHarmonic n + 1 / 4 ≤ oddHarmonic (n + n) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : (∑ _i ∈ Finset.range n, (1 : ℝ) / (4 * (n : ℝ))) = 1 / 4 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      div_mul_eq_div_div, mul_div_cancel₀ _ hn'.ne']
  unfold oddHarmonic
  rw [Finset.sum_range_add]
  refine add_le_add le_rfl ?_
  rw [← hsum]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hidx : 2 * (n + i) + 1 ≤ 4 * n := by omega
  apply one_div_le_one_div_of_le
  · exact Nat.cast_pos.mpr (Nat.succ_pos _)
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_le.mpr hidx : ((2 * (n + i) + 1 : ℕ) : ℝ) ≤ ((4 * n : ℕ) : ℝ))

theorem oddHarmonic_dyadic (m : ℕ) : (m : ℝ) / 4 ≤ oddHarmonic (2 ^ m) := by
  induction m with
  | zero => norm_num [oddHarmonic, Finset.sum_range_one]
  | succ m ih =>
    rw [pow_succ, Nat.mul_two, Nat.cast_succ, add_div]
    exact (add_le_add ih le_rfl).trans (oddHarmonic_double (pow_pos (by decide : 0 < (2 : ℕ)) m))

theorem oddHarmonic_ge (N : ℕ) : 4 * (N : ℝ) ≤ oddHarmonic (2 ^ (16 * N)) := by
  have h := oddHarmonic_dyadic (16 * N)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [h]

end SteklovOdd
