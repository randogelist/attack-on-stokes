import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A6 — Finite complex atomic Stieltjes transform

The finite atomic transform is the algebraic core of the general
absolutely summable atomic-measure construction.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A6

/-- Finite atomic Stieltjes transform. -/
def transform {ι : Type*} (s : Finset ι)
    (weight location : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, weight i / (1 - z * location i)

/-- Finite atomic moment of order j. -/
def moment {ι : Type*} (s : Finset ι)
    (weight location : ι → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ s, weight i * location i ^ j

end Secondgen.Foundations.A6
