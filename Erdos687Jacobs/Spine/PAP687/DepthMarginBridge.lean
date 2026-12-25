import Spine.PAP687.DepthwisePacketBudget
import Spine.PAP687.FinalMargin

/-!
PAP-687 prelean: connect the bounded-depth packet budget to the
strict final survivor margin.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Total PAP budget after summing all bounded depths. -/
def depthwiseTotalBudget
    (K : ℕ) (coefficient operator : ℕ → ℝ) : ℝ :=
  depthPacketBudget K coefficient operator

/-- A depthwise estimate below the residual margin is sufficient
for the final strict margin when the finite-rank and residual
budgets are already included. -/
theorem depthwise_budget_below_remaining
    (rank residual margin : ℝ)
    (K : ℕ) (coefficient operator : ℕ → ℝ)
    (h : rank + residual + depthwiseTotalBudget K coefficient operator
      < margin) :
    totalPAPBudget rank residual
      (depthwiseTotalBudget K coefficient operator) < margin := by
  exact h

end Erdos687Jacobs.Spine.PAP687
