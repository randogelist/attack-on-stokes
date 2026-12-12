import Mathlib

/-! Replace the Chebyshev function by the linear function on a truncated
ramp. Integer division contributes less than one per active index. -/
namespace UniformOddZeta.Distance

theorem psi_ramp (A k N : ℕ) (hk : 0 < k) (ε : ℝ) (he : 0 ≤ ε)
    (h : ∀ y : ℕ, A ≤ y → |Chebyshev.psi (y : ℝ) - (y : ℝ)| ≤ ε * (y : ℝ)) :
    |(∑ x ∈ Finset.range N, (if k * A ≤ x then
        Chebyshev.psi (↑(x / k : ℕ)) - Chebyshev.psi A else 0)) -
      (∑ x ∈ Finset.range N, (if k * A ≤ x then (x : ℝ) / (k : ℝ) - (A : ℝ) else 0))| ≤
      (N : ℝ) * (2 * ε * (N : ℝ) + 1) := by
  have hc : (N : ℝ) * (2 * ε * (N : ℝ) + 1) =
      ∑ _x ∈ Finset.range N, (2 * ε * (N : ℝ) + 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.sum_sub_distrib, ← Real.norm_eq_abs, hc]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro x hx
  rw [Real.norm_eq_abs]
  by_cases ha : k * A ≤ x
  · rw [if_pos ha, if_pos ha]
    have hay : A ≤ x / k := (Nat.le_div_iff_mul_le hk).mpr (by rwa [Nat.mul_comm])
    have hyn : x / k ≤ N := (Nat.div_le_self x k).trans (Finset.mem_range.mp hx).le
    have hy : (↑(x / k : ℕ) : ℝ) ≤ N := by exact_mod_cast hyn
    have hA : (A : ℝ) ≤ N := by exact_mod_cast hay.trans hyn
    have hp := abs_le.mp ((h _ hay).trans (mul_le_mul_of_nonneg_left hy he))
    have hq := abs_le.mp ((h A le_rfl).trans (mul_le_mul_of_nonneg_left hA he))
    have hl : (↑(x / k : ℕ) : ℝ) ≤ (x : ℝ) / (k : ℝ) := Nat.cast_div_le
    have hu : (x : ℝ) / (k : ℝ) < (↑(x / k : ℕ) : ℝ) + 1 := by
      apply (div_lt_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mpr
      have hlt : x < (x / k + 1) * k :=
        (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (x / k))
      exact_mod_cast hlt
    rw [abs_le, mul_assoc (2 : ℝ) ε (N : ℝ)]
    constructor <;> linarith only [hp.1, hp.2, hq.1, hq.2, hl, hu]
  · rw [if_neg ha, if_neg ha, sub_zero, abs_zero]
    positivity

end UniformOddZeta.Distance
