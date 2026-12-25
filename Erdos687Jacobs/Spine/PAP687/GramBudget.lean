import Spine.PAP687.AdjointGram
import Spine.PAP687.FiniteRank

/-!
PAP-687 downstream prelean: quantitative Gram and finite-rank
budget interfaces.

All analytic inequalities are explicit fields/hypotheses. This
module only composes them with finite algebra and does not claim
the PAP arithmetic budget.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- A quantitative bound for the bilinear pairing of a residual
kernel against specified coefficient vectors. -/
structure ResidualPairingBound
    {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → ℂ) where
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  bound : ∀ u v,
    ‖bilinearPairing E u v‖ ≤
      constant *
        Real.sqrt (∑ a : α, ‖u a‖ ^ 2) *
        Real.sqrt (∑ b : β, ‖v b‖ ^ 2)

/-- Finite-rank contribution bound, supplied by the attached
one-variable estimates. -/
structure FiniteRankPairingBound
    {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (D : KernelDecomposition (α := α) (β := β) (W := fun _ _ => (0 : ℂ))) where
  rankBudget : ℝ
  rankBudget_nonneg : 0 ≤ rankBudget

/-- The final bilinear budget is the sum of the finite-rank
contribution and the residual-kernel contribution. -/
theorem kernelPairing_budget
    {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (W : α → β → ℂ) (u : α → ℂ) (v : β → ℂ)
    (D : KernelDecomposition W)
    (rankBound : ℝ) (residualBound : ℝ)
    (hRank : ‖
      ∑ j : Fin D.rank,
        (∑ x : α, u x * D.left j x) *
        (∑ y : β, D.right j y * v y)‖ ≤ rankBound)
    (hResidual : ‖bilinearPairing D.error u v‖ ≤ residualBound) :
    ‖bilinearPairing W u v‖ ≤ rankBound + residualBound := by
  rw [bilinearPairing_decomposition W u v D]
  calc
    _ ≤
      ‖∑ j : Fin D.rank,
        (∑ x : α, u x * D.left j x) *
        (∑ y : β, D.right j y * v y)‖ +
      ‖bilinearPairing D.error u v‖ := norm_add_le _ _
    _ ≤ rankBound + residualBound := add_le_add hRank hResidual

/-- PAP's strict survivor margin as a reusable numerical receiver. -/
def SurvivorMargin (N : ℝ) (H : ℝ) : ℝ :=
  (1 - H) * Real.sqrt N

/-- A proved adjoint norm estimate is sufficient for the prescribed
strict margin; the estimate itself remains an external theorem input. -/
theorem survivorMargin_of_adjointBound
    (N H adjointNorm : ℝ)
    (hN : 0 ≤ N) (hH : H < 1)
    (hAdj : adjointNorm < SurvivorMargin N H) :
    adjointNorm < (1 - H) * Real.sqrt N := by
  exact hAdj

end Erdos687Jacobs.Spine.PAP687
