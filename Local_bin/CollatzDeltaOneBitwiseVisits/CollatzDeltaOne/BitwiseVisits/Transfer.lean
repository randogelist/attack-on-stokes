import CollatzDeltaOne.BitwiseVisits.Spine.Core
import CollatzDeltaOne.BitwiseVisits.Spine.Progressions

/-! No dependency on IntervalSolution or on the exact centered law. -/
namespace CollatzDeltaOne.BitwiseVisits
open Filter Topology
set_option autoImplicit false
set_option exponentiation.threshold 100000

theorem transfer (hi : IntervalBound (2^38053)) :
    ∃ δ : ℝ, AllProgressions δ ∧ HasDensity δ ∧ δ ≤ 1 ∧
      (3 : ℝ) / 2^38053 ≤ δ ∧
      (2097144939978432975608869 : ℝ) / 10^14244 < δ ∧
      (1 : ℝ) / 2^47237 < δ ∧
      (1048572469989216487804434 : ℝ) / 10^14244 < δ ∧
      (1 : ℝ) / 2^47238 < δ := by
  obtain ⟨δ, ha⟩ := progression_density
  exact ⟨δ, ha, from_interval hi ha⟩

theorem ordinary_and_AP :
    ∃ δ : ℝ, AllProgressions δ ∧ HasDensity δ ∧ δ ≤ 1 ∧
      Tendsto ordinaryProduct atTop (𝓝 (defect δ)) := by
  obtain ⟨δ, ha⟩ := progression_density
  have hd := inclusive ha
  exact ⟨δ,ha,hd,upper ha,ordinary_limit hd ha⟩

end CollatzDeltaOne.BitwiseVisits
