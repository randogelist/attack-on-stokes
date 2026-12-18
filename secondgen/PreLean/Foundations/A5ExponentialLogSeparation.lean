import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A5 — Finite exponential-logarithmic separation

Index by distinct pairs (alpha,m). Equal decay exponents with different
logarithmic degrees are allowed. The proof uses a leading asymptotic term
along an arbitrary unbounded subset of natural numbers.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A5

def row {ι : Type*} (s : Finset ι)
    (c α : ι → ℝ) (m : ι → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ s, c i * Real.rpow (n : ℝ) (-α i) *
    (Real.log (n : ℝ)) ^ (m i)

def DistinctPair {ι : Type*} (s : Finset ι)
    (α : ι → ℝ) (m : ι → ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (α i, m i) ≠ (α j, m j)

def VanishesOnUnboundedRows {ι : Type*} (s : Finset ι)
    (c α : ι → ℝ) (m : ι → ℕ) (U : Set ℕ) : Prop :=
  U.Infinite ∧ ∀ n ∈ U, 2 ≤ n → row s c α m n = 0

/-- Elementary asymptotic lemma needed by the finite leading-term proof. -/
def LogPowerDecayTarget (δ : ℝ) (r : ℕ) : Prop :=
  0 < δ →
    Filter.Tendsto
      (fun n : ℕ => Real.rpow (n : ℝ) (-δ) *
        (Real.log (n : ℝ)) ^ r)
      Filter.atTop (nhds 0)

end Secondgen.Foundations.A5
