import CollatzDeltaOne.HarvestTransfer.TwoStep.Spine.Cover
import CollatzDeltaOne.HarvestTransfer.Variable.Spine.Price
import CollatzDeltaOne.HarvestTransfer.Project.Spine.Density

/-! No change in precision or in the weighted estimate. -/
namespace CollatzDeltaOne.HarvestTransfer.TwoStep
open CollatzDeltaOne.Positive.Windows CollatzAP
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

noncomputable def bound : ℝ := Variable.price budget

theorem cover (y : ℕ) (hy : y % 3 ≠ 0) :
    ∃ z, z ≡ y [MOD 3^ChainBound.estimate.rank] ∧
      ∃ k : ℕ, k < budget ∧ orbit k z = 4 := by
  rw [show ChainBound.estimate.rank = 2*s+1 by decide +kernel]
  exact representatives y hy

theorem gain : Variable.price previous < bound :=
  Variable.price_anti (budget_lt.trans cap_lt_previous)

theorem lower {δ : ℝ} (hd : Tendsto CollatzDeltaOne.share atTop (𝓝 δ)) :
    bound ≤ δ :=
  Variable.lower_from ChainBound.estimate budget cover hd

theorem density :
    ∃ δ : ℝ, HasDensity δ ∧ δ ≤ 1 ∧ bound ≤ δ ∧
      1 / (2:ℝ)^budget < δ ∧
      1 / (2:ℝ)^(15702725882987063936 * (3:ℕ)^540000000023237900061) < δ := by
  obtain ⟨δ, _, hu, ht⟩ := ChainBound.density
  have hl := lower ht
  have hc : Variable.price cap < bound := Variable.price_anti budget_lt
  exact ⟨δ, Project.hasDensity_of_share ht, hu, hl, (Variable.binary _).trans_le hl,
    ((Variable.binary _).trans hc).trans_le hl⟩

end CollatzDeltaOne.HarvestTransfer.TwoStep
