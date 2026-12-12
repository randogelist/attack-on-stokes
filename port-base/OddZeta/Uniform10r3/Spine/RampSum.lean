import Mathlib

/-! Exact sum of a truncated linear ramp, including the zero contribution at the threshold. -/
namespace UniformOddZeta.Distance

theorem ramp_sum (A k N : ℕ) (hk : 0 < k) :
    (∑ x ∈ Finset.range N, (if k * A ≤ x then (x : ℝ) / (k : ℝ) - (A : ℝ) else 0)) =
      (↑(N - k * A : ℕ) : ℝ) * ((↑(N - k * A : ℕ) : ℝ) - 1) / (2 * (k : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : k * A ≤ N
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [if_pos h, show N + 1 - k * A = N - k * A + 1 by omega,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub h, Nat.cast_mul]
      field_simp <;> ring
    · rw [if_neg h, show N - k * A = 0 by omega, show N + 1 - k * A = 0 by omega]
      simp

end UniformOddZeta.Distance
