import CollatzDeltaOne.BitwiseVisits.Spine.Base
import R7Descent.Density.Main

/-!
Banthia's stable-set theorem and progression theorem are used at
the ordinary map, with the stable set of all starts reaching one.
-/
namespace CollatzDeltaOne.BitwiseVisits
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false

theorem progression_density : ∃ δ : ℝ, AllProgressions δ := by
  obtain ⟨δ, ht⟩ := CollatzLocal.Descent.stable_density CollatzLocal.Descent.stable_settles
  refine ⟨δ, ?_⟩
  intro u r hr
  have he : CollatzLocal.Descent.Settles = reachesOne := rfl
  have h := CollatzLocal.Descent.lanes CollatzLocal.Descent.stable_settles ht u r hr
  simpa only [he, apCount] using h

end
end CollatzDeltaOne.BitwiseVisits
