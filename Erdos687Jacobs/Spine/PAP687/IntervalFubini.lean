import Mathlib

/-!
PAP-687 downstream prelean: exact finite Fubini form of D201.

The integer interval and product condition are kept explicit.
No estimate for the resulting interval-restricted Möbius sum is
assumed or proved in this file.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Finite sum over divisor variables and the corresponding integer
interval variable. The product constraint is A ≤ e*m < A+B. -/
def intervalFubiniSum
    (E : Finset ℕ) (M : Finset ℤ) (A B : ℤ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) : ℂ :=
  ∑ e ∈ E, ∑ m ∈ M,
    if A ≤ (e : ℤ) * m ∧ (e : ℤ) * m < A + B
    then w e * v m else 0

/-- Exact interchange of the finite divisor and interval variables. -/
theorem intervalFubiniSum_swap
    (E : Finset ℕ) (M : Finset ℤ) (A B : ℤ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) :
    intervalFubiniSum E M A B w v =
      ∑ m ∈ M, ∑ e ∈ E,
        if A ≤ (e : ℤ) * m ∧ (e : ℤ) * m < A + B
        then w e * v m else 0 := by
  classical
  unfold intervalFubiniSum
  exact Finset.sum_comm

/-- The swapped form isolates the interval-restricted coefficient sum
for each fixed outer integer variable. -/
def intervalCoefficient
    (E : Finset ℕ) (A B : ℤ) (m : ℤ) (w : ℕ → ℂ) : ℂ :=
  ∑ e ∈ E,
    if A ≤ (e : ℤ) * m ∧ (e : ℤ) * m < A + B
    then w e else 0

/-- The Fubini sum is the outer phase-weighted sum of interval coefficients. -/
theorem intervalFubiniSum_eq_coefficients
    (E : Finset ℕ) (M : Finset ℤ) (A B : ℤ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) :
    intervalFubiniSum E M A B w v =
      ∑ m ∈ M, v m * intervalCoefficient E A B m w := by
  classical
  rw [intervalFubiniSum_swap]
  unfold intervalCoefficient
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases h : A ≤ (e : ℤ) * m ∧ (e : ℤ) * m < A + B <;>
    simp [h, mul_comm, mul_left_comm, mul_assoc]

end Erdos687Jacobs.Spine.PAP687
