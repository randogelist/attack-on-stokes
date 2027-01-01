import CollatzDeltaOne.AveragedPrefixes.Spine.Definitions
import R7Descent.Density.Main

namespace CollatzDeltaOne.AveragedPrefixes
open Filter Topology
open scoped Classical
set_option autoImplicit false

theorem progression_density : ∃ δ : ℝ, AllProgressions δ := by
  obtain ⟨δ, ht⟩ := CollatzLocal.Descent.stable_density CollatzLocal.Descent.stable_settles
  refine ⟨δ, ?_⟩
  intro u r hr
  have he : CollatzLocal.Descent.Settles = reachesOne := rfl
  have h := CollatzLocal.Descent.lanes CollatzLocal.Descent.stable_settles ht u r hr
  rw [he] at h
  exact h

end CollatzDeltaOne.AveragedPrefixes
