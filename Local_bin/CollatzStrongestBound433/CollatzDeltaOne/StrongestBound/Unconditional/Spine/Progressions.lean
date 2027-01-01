import CollatzDeltaOne.StrongestBound.Unconditional.Spine.ProjectDensity
import CollatzDeltaOne.BitwiseVisits.Spine.Progressions

/-!
Use the fixed-progression theorem from the project's Lean 4.33 port.
Both counts use positive inclusive cutoffs for the ordinary density and
zero-based half-open cutoffs for the progression density.
-/
namespace CollatzDeltaOne.StrongestBound.Unconditional
set_option autoImplicit false

theorem progressions_of_density {δ : ℝ} (hd : HasDensity δ) : AllProgressions δ :=
  CollatzDeltaOne.BitwiseVisits.progressions_of_density hd

theorem ordinary_progressions :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 := by
  obtain ⟨δ, _, hu, hd⟩ := Project.density_exists
  exact ⟨δ, hd, progressions_of_density hd, hu⟩

end CollatzDeltaOne.StrongestBound.Unconditional
