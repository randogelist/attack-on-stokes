import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite GP arithmetic Gram forms

This module uses the canonical Apéry-normalized discrete measure:
weight n = (n+1)^(-3), t_n = (n+1)^(-2), x_n = log(n+1).
The finite truncations are exact. Infinite moment convergence and the
zeta-derivative identification are separate analytic endpoints.
-/

noncomputable section

open scoped BigOperators

namespace Secondgen.GP

/-- The atomic weight of the GP measure at the integer n+1. -/
def weight (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 1) ^ 3)

/-- The monomial feature t^k x^m on the GP support. -/
def feature (k m n : ℕ) : ℝ :=
  (-Real.log ((n : ℝ) + 1)) ^ m /
    (((n : ℝ) + 1) ^ (2 * k))

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  apply div_nonneg
  · norm_num
  · positivity

theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

/-- Finite truncation of the GP moment associated with (k,m). -/
def momentFinite (N k m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, weight n * feature k m n

/-- Finite Gram entry for two monomial coordinates in L²(mu_GP). -/
def gramFinite (N : ℕ) (α β : ℕ × ℕ) : ℝ :=
  ∑ n ∈ Finset.range N,
    weight n * feature α.1 α.2 n * feature β.1 β.2 n

/-- The feature-map quadratic form for a finite coordinate family. -/
def gramQuadratic (N : ℕ) (I : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N,
    weight n * (∑ α ∈ I, c α * feature α.1 α.2 n) ^ 2

/-- The matrix quadratic form built directly from the finite Gram entries. -/
def gramMatrixQuadratic (N : ℕ) (I : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℝ) : ℝ :=
  ∑ α ∈ I, ∑ β ∈ I, c α * c β * gramFinite N α β

/-- The feature-map quadratic is exactly the quadratic form of the
finite Gram matrix. -/
theorem gramQuadratic_eq_matrix (N : ℕ) (I : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℝ) :
    gramQuadratic N I c = gramMatrixQuadratic N I c := by
  classical
  unfold gramQuadratic gramMatrixQuadratic gramFinite
  simp_rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α hα
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β hβ
  rw [← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- Every finite GP feature-map quadratic form is nonnegative. -/
theorem gramQuadratic_nonneg (N : ℕ) (I : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℝ) :
    0 ≤ gramQuadratic N I c := by
  unfold gramQuadratic
  apply Finset.sum_nonneg
  intro n hn
  exact mul_nonneg (weight_nonneg n) (sq_nonneg _)

/-- The finite Gram matrix is positive semidefinite. -/
theorem gramMatrixQuadratic_nonneg (N : ℕ) (I : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℝ) :
    0 ≤ gramMatrixQuadratic N I c := by
  rw [← gramQuadratic_eq_matrix]
  exact gramQuadratic_nonneg N I c

/-- The diagonal entries of the finite GP Gram kernel are nonnegative. -/
theorem gramFinite_self_nonneg (N : ℕ) (α : ℕ × ℕ) :
    0 ≤ gramFinite N α α := by
  unfold gramFinite
  apply Finset.sum_nonneg
  intro n hn
  have hs := sq_nonneg (feature α.1 α.2 n)
  simpa only [pow_two, mul_assoc] using
    (mul_nonneg (weight_nonneg n) hs)

/-- The finite GP Gram kernel is symmetric. -/
theorem gramFinite_symm (N : ℕ) (α β : ℕ × ℕ) :
    gramFinite N α β = gramFinite N β α := by
  unfold gramFinite
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- Complex-bilinear finite GP Gram pairing. The coefficients are not
conjugated, matching the complex-linear tangent convention of PFunctional. -/
def gramPairing (N : ℕ) (I : Finset (ℕ × ℕ))
    (a b : ℕ × ℕ → ℂ) : ℂ :=
  ∑ α ∈ I, ∑ β ∈ I,
    a α * b β * (gramFinite N α β : ℂ)

/-- The finite GP Gram pairing is symmetric in its two arguments. -/
theorem gramPairing_symm (N : ℕ) (I : Finset (ℕ × ℕ))
    (a b : ℕ × ℕ → ℂ) :
    gramPairing N I a b = gramPairing N I b a := by
  classical
  unfold gramPairing
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α hα
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β hβ
  rw [gramFinite_symm]
  ring

end Secondgen.GP
