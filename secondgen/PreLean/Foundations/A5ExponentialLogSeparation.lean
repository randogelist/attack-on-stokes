import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A5 — Finite exponential-logarithmic separation

This module fixes the finite family and its row function. The main
separation theorem still requires the asymptotic lemma
n^(-delta) * (log n)^r -> 0 and a finite leading-term descent.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A5

/-- A finite exponential-polynomial row on integers n ≥ 2. -/
def row {ι : Type*} (s : Finset ι)
    (c α : ι → ℝ) (m : ι → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ s, c i * (n : ℝ) ^ (-α i) * (Real.log (n : ℝ)) ^ (m i)

/-- The distinct-exponent condition required by the separation theorem. -/
def DistinctExponent {ι : Type*} (s : Finset ι) (α : ι → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → α i ≠ α j

end Secondgen.Foundations.A5
