import CollatzDeltaOne.AveragedPrefixes.Core
import CollatzDeltaOne.AveragedPrefixes.Spine.Progressions

/-! No dependency on the interval solution. -/
namespace CollatzDeltaOne.AveragedPrefixes
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000

theorem limits :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 ∧
        Tendsto ordinaryDefect atTop (𝓝 (δ^2 * (1-δ))) := by
  obtain ⟨δ, ha⟩ := progression_density
  have hd := inclusive ha
  have ht := defect_tendsto
    (a := fun n => (count n : ℝ)/n)
    (r := fun n => (apCount 3 2 n : ℝ)/n) hd (ap32_limit hd)
  exact ⟨δ, hd, ha, density_le_one hd, ht⟩

theorem transfer (hi : IntervalBound (2^38053)) :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 ∧
    (3 : ℝ) / 2^38053 ≤ δ ∧
    (5684690861546113563420720 : ℝ) / 10^14243 < δ ∧
    (1 : ℝ) / 2^47232 < δ ∧
    (∀ n : ℕ, 1 ≤ n → 3*(n+1) ≤ 2^38053 * count n) ∧
    (∀ n : ℕ, 1 ≤ n → 3*n+2 ≤ 2^38053 * apCount 3 2 n) ∧
    Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) ∧
    Tendsto ordinaryDefect atTop (𝓝 (δ^2 * (1-δ))) ∧
    9 * (1-δ) ≤ (2 : ℝ)^76106 * (δ^2 * (1-δ)) ∧
    (0 ≤ 1-δ ∧ 1-δ ≤ (2 : ℝ)^94464 * (δ^2 * (1-δ))) ∧
    (δ^2 * (1-δ) = 0 ↔ δ = 1) ∧
    (Tendsto ordinaryDefect atTop (𝓝 0) ↔ δ = 1) := by
  obtain ⟨δ, ha⟩ := progression_density
  have hd := inclusive ha
  exact ⟨δ, hd, ha, of_interval hi hd⟩

end CollatzDeltaOne.AveragedPrefixes
