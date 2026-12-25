import Spine.PAP687.DepthwisePacketBudget
import Spine.PAP687.ResidualOperatorL2

/-!
PAP-687 prelean: bounded-depth multilinear receiver combining
residual L2 operator bounds with depthwise coefficient costs.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Per-depth analytic estimate, with the coefficient and operator
factors kept separate. -/
structure DepthwiseEstimate (K : ℕ) where
  coefficient : ℕ → ℝ
  operator : ℕ → ℝ
  coefficient_nonneg : ∀ k ∈ Finset.range (K + 1), 0 ≤ coefficient k
  operator_nonneg : ∀ k ∈ Finset.range (K + 1), 0 ≤ operator k
  contribution_bound : ℕ → ℝ

/-- The budget attached to a depthwise estimate. -/
def depthwiseEstimateBudget
    (K : ℕ) (E : DepthwiseEstimate K) : ℝ :=
  depthPacketBudget K E.coefficient E.operator

/-- Every per-depth contribution bounded by its coefficient/operator
product is controlled by the total depthwise packet budget. -/
theorem multilinearDepth_budget
    (K : ℕ) (E : DepthwiseEstimate K)
    (actual : ℕ → ℝ)
    (hactual : ∀ k ∈ Finset.range (K + 1),
      actual k ≤ E.coefficient k * E.operator k) :
    (∑ k ∈ Finset.range (K + 1), actual k) ≤
      depthwiseEstimateBudget K E := by
  unfold depthwiseEstimateBudget depthPacketBudget depthBudget
    depthPacketContribution
  exact Finset.sum_le_sum hactual

end Erdos687Jacobs.Spine.PAP687
