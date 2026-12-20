import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Apéry arithmetic anchor

The finite Apéry numbers and their harmonic-weighted companion are defined
with exact rational/integer arithmetic. The classical limiting theorem
B_n / A_n -> zeta(3) is not asserted in this definition module.
-/

noncomputable section

open scoped BigOperators

namespace Secondgen.Apery

/-- The classical Apéry integer sequence. -/
def aperyA (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1),
    (Nat.choose n j) ^ 2 * (Nat.choose (n + j) j) ^ 2

/-- The finite cubic harmonic sum H_j^(3), represented exactly in ℚ. -/
def harmonicCube (j : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (j + 1),
    if r = 0 then 0 else (r : ℚ)⁻¹ ^ 3

/-- The classical Apéry companion: each summand is weighted by
H_{n+j}^{(3)} + H_{n-j}^{(3)}. The subtraction is safe because the sum
ranges over j ≤ n. -/
def aperyB (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    (Nat.choose n j : ℚ) ^ 2 *
      (Nat.choose (n + j) j : ℚ) ^ 2 *
      (harmonicCube (n + j) + harmonicCube (n - j))

/-- Initial value of the Apéry integer sequence. -/
theorem aperyA_zero : aperyA 0 = 1 := by
  norm_num [aperyA]

/-- First nontrivial Apéry integer value. -/
theorem aperyA_one : aperyA 1 = 5 := by
  rw [aperyA, Finset.sum_range_succ, Finset.sum_range_one]
  decide

/-- The cubic harmonic sum at zero vanishes. -/
theorem harmonicCube_zero : harmonicCube 0 = 0 := by
  norm_num [harmonicCube]

/-- The harmonic-weighted companion starts at zero. -/
theorem aperyB_zero : aperyB 0 = 0 := by
  norm_num [aperyB, harmonicCube]

end Secondgen.Apery
