import Mathlib

/-!
PAP-687 prelean: bounded-depth multilinear prime-factor budget.

The inclusion-exclusion depth K is explicit. Each depth-k
contribution receives its own operator estimate; the finite
sum is combined without hiding any depth-dependent loss.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Sum of the absolute depth-k contributions up to K. -/
def depthBudget (K : ℕ) (b : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), b k

/-- Triangle inequality for a finite sum of complex depth contributions. -/
theorem depthSum_norm_le
    (K : ℕ) (z : ℕ → ℂ) :
    ‖∑ k ∈ Finset.range (K + 1), z k‖ ≤
      ∑ k ∈ Finset.range (K + 1), ‖z k‖ := by
  exact norm_sum_le _ _

/-- If every depth contribution has a nonnegative bound, their
total is bounded by the explicit depth budget. -/
theorem depthSum_budget
    (K : ℕ) (z : ℕ → ℂ) (b : ℕ → ℝ)
    (hb : ∀ k ∈ Finset.range (K + 1), ‖z k‖ ≤ b k)
    (hbn : ∀ k ∈ Finset.range (K + 1), 0 ≤ b k) :
    ‖∑ k ∈ Finset.range (K + 1), z k‖ ≤ depthBudget K b := by
  unfold depthBudget
  calc
    _ ≤ ∑ k ∈ Finset.range (K + 1), ‖z k‖ := depthSum_norm_le K z
    _ ≤ ∑ k ∈ Finset.range (K + 1), b k :=
      Finset.sum_le_sum hb

/-- A uniform per-depth estimate gives the explicit factor K+1. -/
theorem depthSum_uniform
    (K : ℕ) (z : ℕ → ℂ) (b : ℝ)
    (hb : 0 ≤ b)
    (h : ∀ k ∈ Finset.range (K + 1), ‖z k‖ ≤ b) :
    ‖∑ k ∈ Finset.range (K + 1), z k‖ ≤ (K + 1 : ℝ) * b := by
  calc
    _ ≤ ∑ k ∈ Finset.range (K + 1), b :=
      depthSum_budget K z (fun _ => b) h (fun _ _ => hb)
    _ = (K + 1 : ℝ) * b := by simp [Finset.sum_const, nsmul_eq_mul]

end Erdos687Jacobs.Spine.PAP687
