import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite GP arithmetic Gram forms

This module isolates the finite, unconditional positivity statement.
It deliberately does not identify the infinite moment sums with zeta
derivatives; that analytic passage is a separate endpoint.
-/

noncomputable section

open scoped BigOperators

namespace Secondgen.GP

/-- The arithmetic feature attached to the coordinate (k,m), evaluated
at the positive integer n+1. The shift avoids the logarithm and denominator
at zero. -/
def feature (k m n : ℕ) : ℝ :=
  (-Real.log ((n : ℝ) + 1)) ^ m /
    (((n : ℝ) + 1) ^ (2 * k + 3))

/-- Finite truncation of the GP moment associated with (k,m). -/
def momentFinite (N k m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, feature k m n

/-- Finite Gram entry for two arithmetic coordinates. -/
def gramFinite (N : ℕ) (α β : ℕ × ℕ) : ℝ :=
  ∑ n ∈ Finset.range N,
    feature α.1 α.2 n * feature β.1 β.2 n

/-- The quadratic form of the finite Gram matrix on a finite coordinate set. -/
def gramQuadratic (N : ℕ) (I : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N,
    (∑ α ∈ I, c α * feature α.1 α.2 n) ^ 2

/-- Every finite GP Gram quadratic form is nonnegative. -/
theorem gramQuadratic_nonneg (N : ℕ) (I : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℝ) :
    0 ≤ gramQuadratic N I c := by
  unfold gramQuadratic
  apply Finset.sum_nonneg
  intro n hn
  exact sq_nonneg _

/-- The diagonal Gram entries are nonnegative. -/
theorem gramFinite_self_nonneg (N : ℕ) (α : ℕ × ℕ) :
    0 ≤ gramFinite N α α := by
  unfold gramFinite
  apply Finset.sum_nonneg
  intro n hn
  simpa only [pow_two] using (sq_nonneg (feature α.1 α.2 n))

/-- The finite Gram kernel is symmetric. -/
theorem gramFinite_symm (N : ℕ) (α β : ℕ × ℕ) :
    gramFinite N α β = gramFinite N β α := by
  unfold gramFinite
  apply Finset.sum_congr rfl
  intro n hn
  ring

end Secondgen.GP
