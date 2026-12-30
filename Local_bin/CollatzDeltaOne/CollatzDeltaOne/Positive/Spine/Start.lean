import CollatzDeltaOne.Positive.Spine.Survival
import CollatzDeltaOne.Positive.Spine.Orbit
import CollatzDeltaOne.Positive.Spine.Variation
import CollatzDeltaOne.Positive.Spine.Cuts

noncomputable section
namespace CollatzDeltaOne.Positive
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem high_cut (m d : ℕ) (ht : 2 ≤ d+m) :
    ∃ y : ℕ, y % 3 ≠ 0 ∧ 1/2 ≤ cut m d y := by
  obtain ⟨y,hy,hw⟩ := high (d+m) ht
  exact ⟨y,hy,hw.trans (cut_lower m d y)⟩

#print axioms high_cut
#print axioms reach
#print axioms mass_le_weight
#print axioms gain_sum
#print axioms mass_step

end CollatzDeltaOne.Positive
end
