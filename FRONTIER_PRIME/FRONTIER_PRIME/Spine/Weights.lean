import FRONTIER_PRIME.Spine.Harmonic
import FRONTIER_PRIME.Spine.Price

/-! A common harmonic weight for the two sieves. The variable bad primes
in the three-form sieve divide a b (b+1). The shift in U pays for b+1. -/
noncomputable section
namespace FrontierPrime

def W (i : ℕ) : ℝ := ((i : ℝ) / (i.totient : ℝ)) ^ 6
def U (i : ℕ) : ℝ := W i + W (i + 1)
def price (i : ℕ) : ℝ := U i / (i : ℝ)

theorem W_nonneg (i : ℕ) : 0 ≤ W i := by
  unfold W
  positivity

theorem U_nonneg (i : ℕ) : 0 ≤ U i :=
  add_nonneg (W_nonneg i) (W_nonneg _)

theorem price_nonneg (i : ℕ) : 0 ≤ price i :=
  div_nonneg (U_nonneg _) (Nat.cast_nonneg _)

private theorem W_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (∑ i ∈ Finset.Icc 1 N, W i) ≤ C * (N : ℝ) := by
  obtain ⟨A, hA, ha⟩ := totientPrice_le
  obtain ⟨B, hB, hb⟩ := divisorPrice_sum
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro N
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 N, A * divisorPrice i := by
      exact Finset.sum_le_sum fun i hi => ha i (Finset.mem_Icc.mp hi).1
    _ ≤ A * (B * (N : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hb N) hA.le
    _ = _ := (mul_assoc _ _ _).symm

theorem U_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (∑ i ∈ Finset.Icc 1 N, U i) ≤ C * (N : ℝ) := by
  obtain ⟨C, hC, h⟩ := W_mean
  refine ⟨3 * C, by positivity, ?_⟩
  intro N
  by_cases hn : N = 0
  · subst N
    rw [Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)]
    simp
  have hn1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hs : (∑ i ∈ Finset.Icc 1 N, W (i+1)) ≤ C * ((N + 1 : ℕ) : ℝ) := by
    calc
      _ = ∑ j ∈ (Finset.Icc 1 N).image (fun i : ℕ => i+1), W j := by
        symm
        apply Finset.sum_image
        intro i _ j _ hij
        exact Nat.add_right_cancel hij
      _ ≤ ∑ j ∈ Finset.Icc 1 (N+1), W j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => W_nonneg j)
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨_, hi'⟩ := Finset.mem_Icc.mp hi
        exact Finset.mem_Icc.mpr (by omega)
      _ ≤ _ := h (N+1)
  unfold U
  rw [Finset.sum_add_distrib]
  push_cast at hs
  nlinarith [h N, mul_le_mul_of_nonneg_left hn1 hC.le]

theorem price_sum :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      (∑ i ∈ Finset.Icc 1 N, price i) ≤ K * (1 + Real.log (N : ℝ)) :=
  harmonic_of_mean U U_nonneg U_mean

end FrontierPrime
end
