import Spine.PAP687.DepthBudget
import Spine.PAP687.PacketL2Budget

/-!
PAP-687 prelean: depthwise coefficient-aware packet budget.

Each inclusion-exclusion depth has its own L2 coefficient and
operator bounds. The resulting total budget keeps every
depth-dependent loss visible.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Per-depth contribution bound. -/
def depthPacketContribution
    (K : ℕ) (c op : ℕ → ℝ) : ℕ → ℝ :=
  fun k => c k * op k

/-- Sum of the depthwise coefficient/operator budgets. -/
def depthPacketBudget
    (K : ℕ) (c op : ℕ → ℝ) : ℝ :=
  depthBudget K (depthPacketContribution K c op)

/-- Nonnegative depthwise data produce a nonnegative total budget. -/
theorem depthPacketBudget_nonneg
    (K : ℕ) (c op : ℕ → ℝ)
    (hc : ∀ k ∈ Finset.range (K + 1), 0 ≤ c k)
    (hop : ∀ k ∈ Finset.range (K + 1), 0 ≤ op k) :
    0 ≤ depthPacketBudget K c op := by
  unfold depthPacketBudget depthBudget depthPacketContribution
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg (hc k hk) (hop k hk)

/-- Componentwise improvement of either coefficient or operator
bounds improves the full depth budget. -/
theorem depthPacketBudget_mono
    (K : ℕ) (c₁ c₂ op₁ op₂ : ℕ → ℝ)
    (hc₁ : ∀ k ∈ Finset.range (K + 1), 0 ≤ c₁ k)
    (hop₁ : ∀ k ∈ Finset.range (K + 1), 0 ≤ op₁ k)
    (hc : ∀ k ∈ Finset.range (K + 1), c₁ k ≤ c₂ k)
    (hop : ∀ k ∈ Finset.range (K + 1), op₁ k ≤ op₂ k)
    (hc₂ : ∀ k ∈ Finset.range (K + 1), 0 ≤ c₂ k)
    (hop₂ : ∀ k ∈ Finset.range (K + 1), 0 ≤ op₂ k) :
    depthPacketBudget K c₁ op₁ ≤ depthPacketBudget K c₂ op₂ := by
  unfold depthPacketBudget depthBudget depthPacketContribution
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul (hc k hk) (hop k hk)
    (hc₁ k hk) (hop₂ k hk)

end Erdos687Jacobs.Spine.PAP687
