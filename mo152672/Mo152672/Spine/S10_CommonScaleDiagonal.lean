import Mo152672.Spine.S09_WeakDerivativeTransport

/-!
# S10 — common scale and local diagonal contract

For each compact exhaustion stage there are finitely many derivative
multi-indices of order at most k. We construct a finite superset by
bounding every coordinate by k, then filter by total order. The common-scale
step intersects the finitely many individual convergence tails.
-/

namespace OMA.S_mo_152672.Spine

open MeasureTheory
open OMA.S_mo_152672

variable {d k : ℕ}
abbrev EucS10 (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A finite set containing every multi-index of total order at most k. -/
def DerivativeIndices (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.pi Finset.univ (fun _ : Fin d => Finset.range (k + 1))).filter
    fun α => (∑ i : Fin d, α i) ≤ k

/-- Common-scale selection contract for one localization stage. -/
def CommonScaleGoal
    (F : (Fin d → ℕ) → ℕ → ℝ≥0∞) (ε : ℝ≥0∞) : Prop :=
  ∃ N, ∀ n ≥ N, ∀ α ∈ DerivativeIndices d k, F α n < ε

/-- Diagonal cofinality contract: every compact subset is eventually
contained in the exhaustion stage used at that index. -/
def ExhaustionDiagonalGoal
    (K : ℕ → Set (EucS10 d)) : Prop :=
  ∀ V, IsCompact V →
    (∃ n₀, ∀ n ≥ n₀, V ⊆ K n)

end OMA.S_mo_152672.Spine
