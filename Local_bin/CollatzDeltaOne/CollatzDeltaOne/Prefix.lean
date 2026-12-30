import CollatzDeltaOne.Spine.Histogram
import CollatzDeltaOne.Spine.Assemble

/-! Independent candidate for the natural-density limit through the
inclusive cutoff. There is no strict lower bound in this module. -/
namespace CollatzDeltaOne
open Filter Topology
set_option autoImplicit false

theorem density_limit :
    ∃ A : ℝ, Tendsto Inverse.mass atTop (𝓝 A) ∧
      0 ≤ A ∧ A / drift ≤ 1 ∧ Tendsto share atTop (𝓝 (A / drift)) :=
  density_of_shell shell_mix

/-- The project count excludes its upper endpoint. -/
theorem prefix_limit :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨A,_,ha,hu,ht⟩ := density_limit
  exact ⟨A / drift, div_nonneg ha drift_pos.le, hu, ht⟩

end CollatzDeltaOne
