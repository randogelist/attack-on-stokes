import CollatzDeltaOne.FrozenReduction.Spine.ProjectDensity
import CollatzDeltaOne.BitwiseVisits.Spine.Progressions

/-! The two inclusive counts use the same ordinary iteration and Icc 1 n. -/
namespace CollatzDeltaOne.FrozenReduction
noncomputable section
open Filter Topology
set_option autoImplicit false

def apCount (u r n : ℕ) : ℕ := BitwiseVisits.apCount u r n

def AllProgressions (δ : ℝ) : Prop :=
  ∀ u r : ℕ, r < u →
    Tendsto (fun n : ℕ => (apCount u r n : ℝ) / n) atTop (𝓝 δ)

theorem progressions_of_density {δ : ℝ} (hd : HasDensity δ) : AllProgressions δ := by
  change BitwiseVisits.HasDensity δ at hd
  exact BitwiseVisits.progressions_of_density hd

end
end CollatzDeltaOne.FrozenReduction
