import Mathlib

namespace RHRedWeakPNT

/-- Sum the boundary and remainder estimates at height L^(D+4). -/
theorem parts_budget (D : ℕ) (x L : ℝ) (hx : 0 ≤ x) (hL : 1 ≤ L)
    (hLarge : (((2 * (D + 4) + 1 : ℕ) : ℝ) * (2 * Real.exp 1)) ≤ L) :
    ((2 * (D + 4) : ℕ) : ℝ) * (2 * (Real.exp 1 * x) * L / L ^ (D + 4)) +
      2 * L ^ (D + 4) * (Real.exp 1 * x) * L / L ^ (2 * (D + 4)) ≤
      x / L ^ (D + 1) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hT : 0 < L ^ (D + 4) := pow_pos hL0 _
  have hsq : L ^ (2 * (D + 4)) = (L ^ (D + 4)) ^ 2 := by
    rw [Nat.mul_comm 2 (D + 4), pow_mul]
  have combine (a T : ℝ) (ht : 0 < T) :
      a * (2 * (Real.exp 1 * x) * L / T) + 2 * T * (Real.exp 1 * x) * L / T ^ 2 =
        (a + 1) * (2 * Real.exp 1) * (x * L) / T := by
    field_simp <;> ring
  rw [Nat.cast_add, Nat.cast_one] at hLarge
  have hL2 : L ≤ L ^ 2 := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hL hL0.le
  have hpow : L ^ (D + 4) = L ^ (D + 1) * L ^ 3 := pow_add L (D + 1) 3
  rw [hsq, combine _ _ hT, div_le_div_iff₀ hT (pow_pos hL0 (D + 1)), hpow]
  calc
    _ ≤ L ^ 2 * (x * L) * L ^ (D + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hLarge.trans hL2) (mul_nonneg hx hL0.le))
        (pow_nonneg hL0.le _)
    _ = _ := by ring

end RHRedWeakPNT
