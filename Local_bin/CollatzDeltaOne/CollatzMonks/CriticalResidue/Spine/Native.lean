import CollatzMonks.CriticalResidue.Spine.Transfer
import CollatzMonks.CriticalResidue.Spine.ProjectDensity
import CollatzDeltaOne.PrimeTransfer.Prices.RefinedDensity
import CollatzDeltaOne.PrimeTransfer.Component.OrdinaryGap

/-! Consequences of the project's native density theorem. Neither the sharp
interval estimate nor the all-progressions limit is used here. -/
namespace CollatzMonks.CriticalResidue
noncomputable section
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Use the project's exact bound, so a change to its rounded
decimal corollary cannot invalidate this adapter. -/
def projectFloor : ℝ := CollatzDeltaOne.Positive.Windows.ChainBound.bound

theorem projectFloor_pos : 0 < projectFloor := by
  unfold projectFloor CollatzDeltaOne.Positive.Windows.ChainBound.bound
  exact mul_pos (by norm_num : (0 : ℝ) < 2544000 / 1000000)
    (CollatzDeltaOne.Positive.floorAt_pos _)

structure NativeConclusion (δ : ℝ) : Prop where
  density : HasDensity δ
  quantitative : projectFloor ≤ δ
  positive : 0 < δ
  upper : δ ≤ 1
  progression : Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ)
  attained : ∀ n, IsLeast (Set.range (J n)) (leastMiss n)
  exactMinimum : ∀ n, leastMiss n = n + count n - count (2*n)
  ordinary : Tendsto ordinaryProduct atTop (𝓝 (product δ))
  centered : CenteredPrefix δ → Tendsto centeredProduct atTop (𝓝 (product δ))
  comparison : product δ ≤ 1-δ ∧ 1-δ ≤ product δ / projectFloor^2
  zero : product δ = 0 ↔ δ = 1
  vanishing : Tendsto ordinaryProduct atTop (𝓝 0) ↔ δ = 1

private theorem density_iff_share {δ : ℝ} :
    HasDensity δ ↔ Tendsto CollatzDeltaOne.share atTop (𝓝 δ) := by
  have he : (fun n : ℕ => (count n : ℝ) / n) = CollatzDeltaOne.share := by
    funext n
    change (count n : ℝ) / n = CollatzDeltaOne.share n
    rw [Project.count_eq_prefix] <;> rfl
  unfold HasDensity
  rw [he]

theorem native_result : ∃ δ : ℝ, NativeConclusion δ := by
  obtain ⟨δ, hl, hu, ht⟩ := CollatzDeltaOne.Positive.Windows.ChainBound.density
  have hd : HasDensity δ := density_iff_share.mpr ht
  have hL : projectFloor ≤ δ := hl
  have hp := projectFloor_pos.trans_le hL
  have ho := ordinary_limit hd
  have hz := root_of_positive hp
  refine ⟨δ, hd, hL, hp, hu,
    lane32 hd, minimum_attained, leastMiss_eq, ho, centered_limit hu,
    comparison_of_lower projectFloor_pos hL hu, hz, ?_⟩
  constructor
  · intro h
    exact hz.mp (tendsto_nhds_unique ho h)
  · intro h
    rw [hz.mpr h] at ho
    exact ho

/-- This equivalence does not assert that the product tends to zero. -/
theorem vanishing_iff_collatz :
    Tendsto ordinaryProduct atTop (𝓝 0) ↔ CollatzDensity.OrdinaryCollatz := by
  obtain ⟨δ, h⟩ := native_result
  have hs := density_iff_share.mp h.density
  rw [h.vanishing, ← CollatzDeltaOne.PrimeTransfer.Component.ordinary_iff]
  constructor
  · intro he
    rw [← he]
    exact hs
  · exact fun h1 => tendsto_nhds_unique hs h1

end
end CollatzMonks.CriticalResidue
