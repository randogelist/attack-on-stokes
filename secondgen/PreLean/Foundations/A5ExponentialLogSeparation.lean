import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A5 — Finite exponential-logarithmic separation

Use exp(-alpha * log n) for n>0 rather than overloaded real powers.
Index by distinct pairs (alpha,m), allowing several logarithmic degrees
at a common decay exponent.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A5

def decay (α : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-α * Real.log (n : ℝ))

def row {ι : Type*} (s : Finset ι)
    (c α : ι → ℝ) (m : ι → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ s, c i * decay (α i) n *
    (Real.log (n : ℝ)) ^ (m i)

def DistinctPair {ι : Type*} (s : Finset ι)
    (α : ι → ℝ) (m : ι → ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (α i, m i) ≠ (α j, m j)

def VanishesOnUnboundedRows {ι : Type*} (s : Finset ι)
    (c α : ι → ℝ) (m : ι → ℕ) (U : Set ℕ) : Prop :=
  U.Infinite ∧ ∀ n ∈ U, 2 ≤ n → row s c α m n = 0

def LogPowerDecayTarget (δ : ℝ) (r : ℕ) : Prop :=
  0 < δ →
    Filter.Tendsto
      (fun n : ℕ => Real.exp (-δ * Real.log (n : ℝ)) *
        (Real.log (n : ℝ)) ^ r)
      Filter.atTop (nhds 0)

end Secondgen.Foundations.A5
