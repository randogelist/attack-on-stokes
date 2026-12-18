import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A5 — Finite exponential-logarithmic separation

The correct indexing is by distinct pairs (alpha,m), not by distinct
alpha alone: several logarithmic orders may share one decay exponent.
The proof groups by alpha and selects the largest remaining m.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A5

/-- A finite exponential-polynomial row on integers n ≥ 2. -/
def row {ι : Type*} (s : Finset ι)
    (c α : ι → ℝ) (m : ι → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ s, c i * (n : ℝ) ^ (-α i) * (Real.log (n : ℝ)) ^ (m i)

/-- Distinct coordinate pairs (decay exponent, logarithmic degree).
Equal decay exponents with different logarithmic degrees are allowed. -/
def DistinctPair {ι : Type*} (s : Finset ι)
    (α : ι → ℝ) (m : ι → ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (α i, m i) ≠ (α j, m j)

/-- The finite coefficient family is nontrivial. -/
def NontrivialCoefficients {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) : Prop :=
  ∃ i ∈ s, c i ≠ 0

/-- Exact row-vanishing hypothesis used by the separation endpoint. -/
def VanishesOnUnboundedRows {ι : Type*} (s : Finset ι)
    (c α : ι → ℝ) (m : ι → ℕ) (U : Set ℕ) : Prop :=
  ∀ n ∈ U, 2 ≤ n → row s c α m n = 0

end Secondgen.Foundations.A5
