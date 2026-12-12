import Mathlib

/-! Elementary integral bounds for power sums, via finite differences. -/
noncomputable section
namespace UniformOddZeta.Sampling

def totalPow (a p : ℕ) : ℝ :=
  ∑ j ∈ Finset.range a, (↑(j + 1 : ℕ) : ℝ) ^ p

theorem totalPow_succ (a p : ℕ) :
    totalPow (a + 1) p = totalPow a p + ((a : ℝ) + 1) ^ p := by
  simp only [totalPow, Finset.sum_range_succ, Nat.cast_succ]

/-- The finite difference of a power lies between its two endpoint slopes. -/
theorem power_step_bounds (x : ℝ) (hx : 0 ≤ x) (p : ℕ) :
    ((p : ℝ) + 1) * x ^ p ≤ (x + 1) ^ (p + 1) - x ^ (p + 1) ∧
    (x + 1) ^ (p + 1) - x ^ (p + 1) ≤ ((p : ℝ) + 1) * (x + 1) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h := pow_le_pow_left₀ hx (show x ≤ x + 1 by linarith) (p + 1)
    simp only [Nat.cast_succ, pow_succ] at ih h ⊢
    constructor
    · linear_combination x * ih.1 + h
    · linear_combination (x + 1) * ih.2 + h

theorem totalPow_bounds (a p : ℕ) :
    (a : ℝ) ^ (p + 1) ≤ ((p : ℝ) + 1) * totalPow a p ∧
    ((p : ℝ) + 1) * totalPow a p ≤ ((a : ℝ) + 1) ^ (p + 1) := by
  induction a with
  | zero => simp [totalPow]
  | succ a ih =>
    have hl := (power_step_bounds (a : ℝ) (by positivity) p).2
    have hu := (power_step_bounds ((a : ℝ) + 1) (by positivity) p).1
    rw [totalPow_succ, Nat.cast_succ]
    constructor
    · linear_combination ih.1 + hl
    · linear_combination ih.2 + hu

theorem totalPow_lower (a p : ℕ) :
    (a : ℝ) ^ (p + 1) ≤ ((p : ℝ) + 1) * totalPow a p :=
  (totalPow_bounds a p).1

theorem totalPow_upper (a p : ℕ) :
    ((p : ℝ) + 1) * totalPow a p ≤ ((a : ℝ) + 1) ^ (p + 1) :=
  (totalPow_bounds a p).2

end UniformOddZeta.Sampling
