import CollatzDeltaOne.StrongestBound.Unconditional.Spine.Numerals
import CollatzDeltaOne.StrongestBound.Unconditional.Spine.Progressions

/-! This target has no dependency on the external interval proof. -/
namespace CollatzDeltaOne.StrongestBound.Unconditional
open Filter Topology
set_option autoImplicit false
set_option exponentiation.threshold 100000

theorem ordinary_and_AP :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 ∧
      Tendsto defect atTop (𝓝 (δ^2 * (1 - δ))) := by
  obtain ⟨δ, hd, ha, hu⟩ := ordinary_progressions
  exact ⟨δ, hd, ha, hu, defect_limit hd⟩

theorem of_interval (h : IntervalBound (2^38053)) :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 ∧
      (3 : ℝ) / 2^38053 ≤ δ ∧
      (243322483044101087644460 : ℝ) / 10^14598 < δ ∧
      (1 : ℝ) / 2^48416 < δ := by
  obtain ⟨δ, hd, ha, hu, _⟩ := ordinary_and_AP
  exact ⟨δ, hd, ha, hu, transfer h hd⟩

#print axioms ordinary_and_AP
#print axioms of_interval

end CollatzDeltaOne.StrongestBound.Unconditional
