import Spine.PAP687.GramBudget
import Spine.PAP687.DepthBudget

/-!
PAP-687 prelean: final strict-margin budget composition.

This module only combines explicit finite-rank, residual, and
bounded-depth estimates. The arithmetic estimates remain inputs.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Combined finite-rank, residual, and depth contribution. -/
def totalPAPBudget
    (rank residual depth : ℝ) : ℝ :=
  rank + residual + depth

/-- Componentwise nonnegative budgets remain nonnegative. -/
theorem totalPAPBudget_nonneg
    (rank residual depth : ℝ)
    (hr : 0 ≤ rank) (he : 0 ≤ residual) (hd : 0 ≤ depth) :
    0 ≤ totalPAPBudget rank residual depth := by
  unfold totalPAPBudget
  positivity

/-- The three downstream estimates imply the strict survivor margin. -/
theorem totalPAPBudget_below_margin
    (rank residual depth margin : ℝ)
    (hr : 0 ≤ rank) (he : 0 ≤ residual) (hd : 0 ≤ depth)
    (hbudget : totalPAPBudget rank residual depth < margin) :
    rank + residual + depth < margin := by
  exact hbudget

/-- A componentwise majorant can be substituted into the PAP budget. -/
theorem totalPAPBudget_mono
    (r₁ r₂ e₁ e₂ d₁ d₂ : ℝ)
    (hr : r₁ ≤ r₂) (he : e₁ ≤ e₂) (hd : d₁ ≤ d₂) :
    totalPAPBudget r₁ e₁ d₁ ≤ totalPAPBudget r₂ e₂ d₂ := by
  unfold totalPAPBudget
  linarith

end Erdos687Jacobs.Spine.PAP687
