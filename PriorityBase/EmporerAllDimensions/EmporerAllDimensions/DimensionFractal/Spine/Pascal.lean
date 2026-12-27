import EmporerAllDimensions.DimensionFractal.Spine.Core
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A ternary digit of the moving-basis coefficients

Three Pascal steps in characteristic three leave two translates of the
starting row. At the left boundary only one translate contributes.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

private theorem pascal_left (a : ℕ) : P a 0 = 1 := by
  simp [P]

private theorem pascal_top (b : ℕ) : P 0 (b+1) = 0 := by
  unfold P
  rw [Nat.choose_eq_zero_of_lt (Nat.succ_pos b), Nat.cast_zero]

private theorem pascal_step (a b : ℕ) :
    P (a+1) (b+1) = P a b + P a (b+1) := by
  unfold P
  rw [Nat.choose_succ_succ, Nat.cast_add] <;> exact add_comm _ _

private theorem pascal_three_zero : (3 : ZMod 3) = 0 := by decide

private theorem pascal_boundary (a : ℕ) :
    P (a+3) 1 = P a 1 ∧ P (a+3) 2 = P a 2 := by
  constructor
  · change P (a+1+1+1) (0+1) = P a (0+1)
    calc
      _ = P a (0+1) + 3 := by
        simp only [pascal_step, pascal_left]
        ring
      _ = _ := by rw [pascal_three_zero, add_zero]
  · change P (a+1+1+1) (0+1+1) = P a (0+1+1)
    calc
      _ = P a (0+1+1) + 3 * (P a (0+1) + 1) := by
        simp only [pascal_step, pascal_left]
        ring
      _ = _ := by rw [pascal_three_zero, zero_mul, add_zero]

private theorem pascal_three (a b : ℕ) :
    P (a+3) (b+3) = P a b + P a (b+3) := by
  change P (a+1+1+1) (b+1+1+1) = P a b + P a (b+1+1+1)
  calc
    _ = P a b + P a (b+1+1+1) + 3 * (P a (b+1) + P a (b+1+1)) := by
      simp only [pascal_step]
      ring
    _ = _ := by rw [pascal_three_zero, zero_mul, add_zero]

private theorem pascal_three_offset (a b j : ℕ) :
    P (a+3) (b+3+j) = P a (b+j) + P a (b+3+j) := by
  rw [Nat.add_right_comm b 3 j, pascal_three]

/-- Every third row has exactly the old row in the columns divisible by
three, with two zeros inserted between consecutive entries. -/
theorem P_block_zero (a b : ℕ) :
    P (3*a) (3*b) = P a b ∧
    P (3*a) (3*b+1) = 0 ∧ P (3*a) (3*b+2) = 0 := by
  induction a generalizing b with
  | zero =>
    rw [Nat.mul_zero]
    cases b with
    | zero => exact ⟨rfl, pascal_top 0, pascal_top 1⟩
    | succ b =>
      rw [Nat.mul_succ 3 b]
      exact ⟨(pascal_top (3*b+2)).trans (pascal_top b).symm,
        pascal_top (3*b+3), pascal_top (3*b+4)⟩
  | succ a ih =>
    rw [Nat.mul_succ 3 a]
    cases b with
    | zero =>
      have h := ih 0
      simp only [Nat.mul_zero, Nat.zero_add] at h ⊢
      obtain ⟨h₁, h₂⟩ := pascal_boundary (3*a)
      exact ⟨(pascal_left _).trans (pascal_left _).symm,
        h₁.trans h.2.1, h₂.trans h.2.2⟩
    | succ b =>
      obtain ⟨h₀, h₁, h₂⟩ := ih b
      have h := ih (b+1)
      rw [Nat.mul_succ 3 b] at h ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [pascal_three, h₀, h.1, pascal_step]
      · rw [pascal_three_offset, h₁, h.2.1, zero_add]
      · rw [pascal_three_offset, h₂, h.2.2, zero_add]

/-- The row immediately below each sparse row has copies in columns
zero and one of every block. -/
theorem P_block_one (a b : ℕ) :
    P (3*a+1) (3*b) = P a b ∧
    P (3*a+1) (3*b+1) = P a b ∧ P (3*a+1) (3*b+2) = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := P_block_zero a b
  refine ⟨?_, ?_, ?_⟩
  · cases b with
    | zero => simp [pascal_left]
    | succ b =>
      rw [Nat.mul_succ 3 b] at h₀ ⊢
      change P (3*a+1) (3*b+2+1) = P a (b+1)
      rw [pascal_step, (P_block_zero a b).2.2, zero_add]
      exact h₀
  · rw [pascal_step, h₀, h₁, add_zero]
  · change P (3*a+1) (3*b+1+1) = 0
    rw [pascal_step, h₁, h₂, zero_add]

/-- The third row has the factor pattern 1, 2, 1. -/
theorem P_block_two (a b : ℕ) :
    P (3*a+2) (3*b) = P a b ∧
    P (3*a+2) (3*b+1) = P a b + P a b ∧ P (3*a+2) (3*b+2) = P a b := by
  obtain ⟨h₀, h₁, h₂⟩ := P_block_one a b
  refine ⟨?_, ?_, ?_⟩
  · cases b with
    | zero => simp [pascal_left]
    | succ b =>
      rw [Nat.mul_succ 3 b] at h₀ ⊢
      change P (3*a+1+1) (3*b+2+1) = P a (b+1)
      rw [pascal_step, (P_block_one a b).2.2, zero_add]
      exact h₀
  · change P (3*a+1+1) (3*b+1) = P a b + P a b
    rw [pascal_step, h₀, h₁]
  · change P (3*a+1+1) (3*b+1+1) = P a b
    rw [pascal_step, h₁, h₂, add_zero]

/-- One step of the base-three Lucas factorization. -/
theorem P_ternary (a b : ℕ) (i j : Fin 3) :
    P (3*a+i.val) (3*b+j.val) = P a b * P i.val j.val := by
  obtain ⟨h₀₀, h₀₁, h₀₂⟩ := P_block_zero a b
  obtain ⟨h₁₀, h₁₁, h₁₂⟩ := P_block_one a b
  obtain ⟨h₂₀, h₂₁, h₂₂⟩ := P_block_two a b
  have p₀₁ : P 0 1 = 0 := pascal_top 0
  have p₀₂ : P 0 2 = 0 := pascal_top 1
  have p₁₁ : P 1 1 = 1 := by decide
  have p₁₂ : P 1 2 = 0 := by decide
  have p₂₁ : P 2 1 = 2 := by decide
  have p₂₂ : P 2 2 = 1 := by decide
  fin_cases i <;> fin_cases j <;>
    simp [pascal_left, p₀₁, p₀₂, p₁₁, p₁₂, p₂₁, p₂₂, mul_two,
      h₀₀, h₀₁, h₀₂, h₁₀, h₁₁, h₁₂, h₂₀, h₂₁, h₂₂]

end EmporerAllDimensions.DimensionFractal
