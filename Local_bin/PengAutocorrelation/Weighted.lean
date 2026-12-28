import PengCore
import Mathlib.Analysis.Complex.Exponential

/-!
# Weighted Cauchy–Schwarz for the walk windows

The exponential weights cancel in each pair of factors. The cubic identity
`(y x i)^3 = x i * (v x i)^2` then yields the required square, even at zero.
-/

namespace Peng
open Finset

/-- The window product estimate for J, with arbitrary nonnegative cutoff
`phi` and real tilt `f`. Only values on the summation set matter. -/
theorem weighted_cauchy (I : Finset ℕ) (x phi f : ℕ → ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hphi : ∀ i ∈ I, 0 ≤ phi i) :
    (∑ i ∈ I, (y x i * phi i) * Real.sqrt (y x i * phi i)) ≤
      Real.sqrt ((∑ i ∈ I, x i * (phi i * Real.sqrt (phi i)) * Real.exp (-(f i))) *
        (∑ i ∈ I, (v x i) ^ 2 * (phi i * Real.sqrt (phi i)) * Real.exp (f i))) := by
  have hw (i : ℕ) (hi : i ∈ I) : 0 ≤ phi i * Real.sqrt (phi i) :=
    mul_nonneg (hphi i hi) (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul I ?_ ?_ ?_
  · intro i hi
    exact mul_nonneg (mul_nonneg (hx i hi) (hw i hi)) (Real.exp_pos _).le
  · intro i hi
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hw i hi)) (Real.exp_pos _).le
  · intro i hi
    have hy : 0 ≤ y x i * phi i :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg i) (hx i hi)) (hphi i hi)
    have he : Real.exp (-(f i)) * Real.exp (f i) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    apply le_of_eq
    rw [mul_pow, Real.sq_sqrt hy, v_sq]
    unfold y
    calc
      _ = (i : ℝ) ^ 3 * x i ^ 3 * phi i ^ 2 * Real.sqrt (phi i) ^ 2 *
          (Real.exp (-(f i)) * Real.exp (f i)) := by
        rw [Real.sq_sqrt (hphi i hi), he]
        ring
      _ = _ := by ring

/-- The window product estimate for D is the constant-cutoff case. -/
theorem weighted_cauchy_one (I : Finset ℕ) (x f : ℕ → ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i) :
    (∑ i ∈ I, y x i * Real.sqrt (y x i)) ≤
      Real.sqrt ((∑ i ∈ I, x i * Real.exp (-(f i))) *
        (∑ i ∈ I, (v x i) ^ 2 * Real.exp (f i))) := by
  simpa using weighted_cauchy I x (fun _ => 1) f hx (fun _ _ => zero_le_one)

end Peng
