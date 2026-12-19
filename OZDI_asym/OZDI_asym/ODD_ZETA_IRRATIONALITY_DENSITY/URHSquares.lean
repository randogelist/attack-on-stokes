import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHProfile

/-!
# Prefixes at squares and blocks between consecutive squares

Squaring a dyadic cutoff doubles its level. For nonnegative terms one
can therefore test subpower growth on the squares of the dyadic cutoffs.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

theorem square_prefix {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∑ k ∈ Finset.range (2 ^ n), u k) ≤ C * ((2 : ℝ) ^ n) ^ ε) ↔
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∑ k ∈ Finset.range ((2 ^ n) ^ 2), u k) ≤ C * ((2 : ℝ) ^ n) ^ ε) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hc⟩ := h (ε / 2) (half_pos hε)
    refine ⟨C, hC, ?_⟩
    intro n
    have hn := hc (n + n)
    have hp : 0 < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    rw [pow_add, pow_add, Real.mul_rpow hp.le hp.le, ← Real.rpow_add hp,
      show ε / 2 + ε / 2 = ε by ring] at hn
    simpa only [sq] using hn
  · intro h ε hε
    obtain ⟨C, hC, hc⟩ := h ε hε
    refine ⟨C, hC, ?_⟩
    intro n
    have hle : (2 : ℕ) ^ n ≤ (2 ^ n) ^ 2 := by
      rw [← pow_mul]
      exact pow_right_mono₀ one_le_two (by omega)
    refine le_trans ?_ (hc n)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
      (fun k _ _ => hu k)

/-- The block beginning at j² contains exactly 2j + 1 terms. -/
theorem square_blocks (u : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (N ^ 2), u k) =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range (2 * j + 1), u (j ^ 2 + i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs : (N + 1) ^ 2 = N ^ 2 + (2 * N + 1) := by ring
    rw [Finset.sum_range_succ, hs, Finset.sum_range_add, ih]

#print axioms square_prefix
#print axioms square_blocks

end Secondgen.Admission.OddURH

end
