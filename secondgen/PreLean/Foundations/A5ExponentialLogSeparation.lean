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


/-- The nonzero leading term, normalized by its own positive row factor.
This is the analytic provider, not an assumption-free separation result. -/
def LeadingRowRecovery {ι : Type*} (s : Finset ι)
    (c α : ι → ℝ) (m : ι → ℕ) (q : ℕ → ℕ) : Prop :=
  (∃ i ∈ s, c i ≠ 0) →
    ∃ i ∈ s, c i ≠ 0 ∧
      Filter.Tendsto
        (fun k : ℕ => row s c α m (q k) /
          (decay (α i) (q k) * (Real.log (q k : ℝ)) ^ (m i)))
        Filter.atTop (nhds (c i))

/-- Separation receiver: once the leading-term limit has been proved along
the chosen row sequence, exact row vanishing contradicts nonzero support.
No claim of a native work pass or of the provider is made here. -/
theorem separation_of_leading_row_recovery {ι : Type*} (s : Finset ι)
    (c α : ι → ℝ) (m : ι → ℕ) (q : ℕ → ℕ)
    (hrec : LeadingRowRecovery s c α m q)
    (hzero : ∀ k, row s c α m (q k) = 0) :
    ∀ i ∈ s, c i = 0 := by
  intro i hi
  by_contra hci
  obtain ⟨j, _, hcj, hlim⟩ := hrec ⟨i, hi, hci⟩
  have heq :
      (fun k : ℕ => row s c α m (q k) /
        (decay (α j) (q k) * (Real.log (q k : ℝ)) ^ (m j))) =
        (fun _ : ℕ => (0 : ℝ)) := by
    funext k
    rw [hzero k, zero_div]
  rw [heq] at hlim
  have hlim0 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ))
      Filter.atTop (nhds 0) := tendsto_const_nhds
  exact hcj (tendsto_nhds_unique hlim hlim0)

end Secondgen.Foundations.A5
