import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-! Finite weighted Schur estimates for the caloric Fourier modes.
Normalize the amplitudes by their weights. The symmetric kernel then
charges each squared difference nonnegatively, so its quadratic form
is bounded by the diagonal row energy. -/

set_option autoImplicit false
open scoped BigOperators

namespace QuasiFeffermanB

private theorem pair_le_squares (a b : ℝ) : a * b + a * b ≤ a ^ 2 + b ^ 2 := by
  calc
    a * b + a * b ≤ (a * b + a * b) + (a - b) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = a ^ 2 + b ^ 2 := by ring

private theorem weighted_square (x u v : ℝ) (hu : 0 < u) :
    (u * v) * (x ^ 2 * (v / u)) = (x * v) ^ 2 := by
  calc
    (u * v) * (x ^ 2 * (v / u)) = (u * (v / u)) * (x ^ 2 * v) := by ring
    _ = (x * v) ^ 2 := by rw [mul_div_cancel₀ _ hu.ne']; ring

/-- Weighted two-variable estimate, with either sign allowed for the amplitudes. -/
theorem WEIGHTED_SCHUR_PAIR
    (x y u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    2 * x * y ≤ x ^ 2 * (v / u) + y ^ 2 * (u / v) := by
  apply (mul_le_mul_iff_right₀ (mul_pos hu hv)).mp
  calc
    (u * v) * (2 * x * y) = (x * v) * (y * u) + (x * v) * (y * u) := by ring
    _ ≤ (x * v) ^ 2 + (y * u) ^ 2 := pair_le_squares _ _
    _ = (u * v) * (x ^ 2 * (v / u) + y ^ 2 * (u / v)) := by
      rw [mul_add, weighted_square x u v hu,
        mul_comm u v, weighted_square y v u hv]

private theorem symmetric_row_bound {ι : Type*} (s : Finset ι) (K : ι → ι → ℝ)
    (z : ι → ℝ) (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hs : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i) :
    (∑ i ∈ s, ∑ j ∈ s, K i j * z i * z j) ≤ ∑ i ∈ s, ∑ j ∈ s, K i j * z i ^ 2 := by
  have swap : (∑ i ∈ s, ∑ j ∈ s, K i j * z j ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, K i j * z i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j hj i hi]
  have doubled :
      (∑ i ∈ s, ∑ j ∈ s, (K i j * z i * z j + K i j * z i * z j)) ≤
        ∑ i ∈ s, ∑ j ∈ s, (K i j * z i ^ 2 + K i j * z j ^ 2) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    simpa only [mul_add, ← mul_assoc] using
      mul_le_mul_of_nonneg_left (pair_le_squares (z i) (z j)) (hn i hi j hj)
  simp only [Finset.sum_add_distrib, swap] at doubled
  exact le_of_mul_le_mul_left (by simpa only [two_mul] using doubled) (zero_lt_two : (0 : ℝ) < 2)

/-- Each row may have its own caloric diagonal majorant. -/
theorem FINITE_WEIGHTED_SCHUR_DIAGONAL
    {ι : Type*} (s : Finset ι) (M : ι → ι → ℝ) (w x d : ι → ℝ)
    (hM : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ M i j)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, M i j = M j i)
    (hw : ∀ i ∈ s, 0 < w i)
    (hrow : ∀ i ∈ s, (∑ j ∈ s, M i j * w j) ≤ d i * w i) :
    (∑ i ∈ s, ∑ j ∈ s, M i j * x i * x j) ≤ ∑ i ∈ s, d i * x i ^ 2 := by
  let z (i : ι) := x i / w i
  let K (i j : ι) := M i j * w i * w j
  have recover (i : ι) (hi : i ∈ s) : w i * z i = x i :=
    mul_div_cancel₀ _ (hw i hi).ne'
  have nonneg (i) (hi : i ∈ s) (j) (hj : j ∈ s) : 0 ≤ K i j :=
    mul_nonneg (mul_nonneg (hM i hi j hj) (hw i hi).le) (hw j hj).le
  have symm (i) (hi : i ∈ s) (j) (hj : j ∈ s) : K i j = K j i := by
    dsimp only [K]
    rw [hsym i hi j hj, mul_right_comm]
  have row (i) (hi : i ∈ s) : (∑ j ∈ s, K i j * z i ^ 2) ≤ d i * x i ^ 2 := by
    calc
      (∑ j ∈ s, K i j * z i ^ 2) = (w i * z i ^ 2) * ∑ j ∈ s, M i j * w j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [K]
        ring
      _ ≤ (w i * z i ^ 2) * (d i * w i) :=
        mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg (hw i hi).le (sq_nonneg _))
      _ = d i * (w i * z i) ^ 2 := by ring
      _ = d i * x i ^ 2 := by rw [recover i hi]
  calc
    (∑ i ∈ s, ∑ j ∈ s, M i j * x i * x j) = ∑ i ∈ s, ∑ j ∈ s, K i j * z i * z j := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      calc
        M i j * x i * x j = M i j * (w i * z i) * (w j * z j) := by rw [recover i hi, recover j hj]
        _ = K i j * z i * z j := by dsimp only [K]; ring
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, K i j * z i ^ 2 := symmetric_row_bound s K z nonneg symm
    _ ≤ ∑ i ∈ s, d i * x i ^ 2 := Finset.sum_le_sum row

/-- Constant row budgets specialize the diagonal estimate. -/
theorem FINITE_WEIGHTED_SCHUR
    {ι : Type*} (s : Finset ι) (M : ι → ι → ℝ) (w x : ι → ℝ) (C : ℝ)
    (hM : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ M i j)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, M i j = M j i)
    (hw : ∀ i ∈ s, 0 < w i)
    (hrow : ∀ i ∈ s, (∑ j ∈ s, M i j * w j) ≤ C * w i) :
    (∑ i ∈ s, ∑ j ∈ s, M i j * x i * x j) ≤ C * ∑ i ∈ s, x i ^ 2 := by
  simpa only [Finset.mul_sum] using
    FINITE_WEIGHTED_SCHUR_DIAGONAL s M w x (fun _ => C) hM hsym hw hrow

/-- On the unit torus the Schur bound and the subcritical radius give the strict caloric budget. -/
theorem STRICT_H12_TO_CALORIC_SQUARE
    (H Q ν : ℝ)
    (hSchur : Q ^ 2 ≤ H / (4 * Real.pi))
    (hsmall : H < 2 * Real.pi * ν ^ 2) :
    Q ^ 2 < ν ^ 2 / 2 := by
  have hden : 0 < 4 * Real.pi := mul_pos (Nat.cast_pos.mpr (by decide : 0 < 4)) Real.pi_pos
  apply hSchur.trans_lt
  apply (div_lt_iff₀ hden).mpr
  calc
    H < 2 * Real.pi * ν ^ 2 := hsmall
    _ = ν ^ 2 / 2 * (4 * Real.pi) := by ring

end QuasiFeffermanB
