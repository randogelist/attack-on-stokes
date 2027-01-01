import CollatzDeltaOne.BitwiseVisits.Spine.Ceiling
import CollatzDeltaOne.BitwiseVisits.Spine.Defect
import CollatzDeltaOne.BitwiseVisits.Spine.Inclusive
import CollatzDeltaOne.BitwiseVisits.Spine.Progressions

/-! Independent single-revision interface. It needs the progression
release and its basin theorems, without any interval package. -/
namespace CollatzDeltaOne.BitwiseVisits
open Filter Topology
set_option autoImplicit false

theorem criterion :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ 0 < δ ∧ δ ≤ 1 ∧
      Tendsto ordinaryProduct atTop (𝓝 (defect δ)) ∧
      (Tendsto ordinaryProduct atTop (𝓝 0) ↔ ∀ x : ℕ, 0 < x → reachesOne x) ∧
      (CenteredLaw δ → (WX02 ↔ ∀ x : ℕ, 0 < x → reachesOne x)) := by
  obtain ⟨δ,ht⟩ := CollatzLocal.Descent.stable_density CollatzLocal.Descent.stable_settles
  have hp := CollatzLocal.Pace.basin_pos ht
  have ha : AllProgressions δ := by
    intro u r hr
    have he : CollatzLocal.Descent.Settles = reachesOne := rfl
    simpa only [he, apCount] using
      CollatzLocal.Descent.lanes CollatzLocal.Descent.stable_settles ht u r hr
  have hd := inclusive ha
  have hu := upper ha
  have hl := ordinary_limit hd ha
  have h1 := one_iff_universal ha
  exact ⟨δ,hd,ha,hp,hu,hl,(zero_limit_iff hp hl).trans h1,
    fun hc => (wx02_iff hu hc).trans h1⟩

end CollatzDeltaOne.BitwiseVisits
