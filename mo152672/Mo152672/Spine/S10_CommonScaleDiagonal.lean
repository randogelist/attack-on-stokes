import Mo152672.Spine.S09_WeakDerivativeTransport

/-!
# S10 — common scale and local diagonal contract

For each compact exhaustion stage there are finitely many derivative
multi-indices of order at most k. The common-scale step intersects their
individual convergence tails. The final diagonal must also ensure that
each fixed compact set is eventually contained in the chosen exhaustion
stage.
-/

namespace OMA.S_mo_152672.Spine

open MeasureTheory
open OMA.S_mo_152672

variable {d k : ℕ}
abbrev EucS10 (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Finite family of derivative indices up to order k. -/
def DerivativeIndices (d k : ℕ) : Finset (Fin d → ℕ) :=
  Finset.univ.filter fun α => (∑ i : Fin d, α i) ≤ k

/-- Common-scale selection contract for one localization stage. -/
def CommonScaleGoal
    (p : ℝ≥0∞) (μ : Measure (EucS10 d))
    (F : (Fin d → ℕ) → ℕ → ℝ≥0∞) (ε : ℝ≥0∞) : Prop :=
  ∃ N, ∀ n ≥ N, ∀ α ∈ DerivativeIndices d k, F α n < ε

/-- Diagonal cofinality contract: every compact subset is eventually
contained in the exhaustion stage used at that index. -/
def ExhaustionDiagonalGoal
    (K : ℕ → Set (EucS10 d)) : Prop :=
  ∀ V, IsCompact V →
    (∃ n₀, ∀ n ≥ n₀, V ⊆ K n)

end OMA.S_mo_152672.Spine
