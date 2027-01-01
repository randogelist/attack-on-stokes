import CollatzDeltaOne.StrongestBound.Unconditional.Spine.ProjectDensity
import CollatzDeltaOne.StrongestBound.Unconditional.Spine.Defect
import CollatzDeltaOne.PrimeTransfer.Prices.RefinedDensity

/-!
Project-only density and Monks transfer. The explicit local positive
bound is weaker than the 38053 interval result. This module has no
dependency on the external interval proof or the AP library.
-/
namespace CollatzDeltaOne.StrongestBound.Unconditional.Project
open Filter Topology
set_option autoImplicit false
set_option exponentiation.threshold 4000
set_option maxHeartbeats 3200000

private theorem pos_lower {δ : ℝ} {e : ℕ} (h : 1 / (10 : ℝ)^e < δ) : 0 < δ :=
  lt_trans (div_pos zero_lt_one (pow_pos (by norm_num : (0 : ℝ) < 10) e)) h

theorem main :
    ∃ δ : ℝ, HasDensity δ ∧ δ ≤ 1 ∧
      0 < δ ∧ CollatzDeltaOne.Positive.Windows.ChainBound.bound ≤ δ ∧
      Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) ∧
      Tendsto defect atTop (𝓝 (δ^2 * (1-δ))) ∧
      (Tendsto defect atTop (𝓝 0) ↔ δ = 1) := by
  obtain ⟨δ, hl, hu, ht⟩ := CollatzDeltaOne.Positive.Windows.ChainBound.natural_density
  have hd : HasDensity δ := by simpa only [HasDensity, count_eq_prefix] using ht
  have hp : 0 < δ := pos_lower hl
  exact ⟨δ, hd, hu, hp, CollatzDeltaOne.Positive.Windows.ChainBound.lower ht,
    monks_limit hd, defect_limit hd, zero_iff_one hd hp⟩

theorem positive_of_density {δ : ℝ} (hd : HasDensity δ) : 0 < δ := by
  obtain ⟨d, hd', _, hl, _⟩ := main
  unfold HasDensity at hd hd'
  have he : d = δ := tendsto_nhds_unique hd' hd
  exact he ▸ hl

end CollatzDeltaOne.StrongestBound.Unconditional.Project
