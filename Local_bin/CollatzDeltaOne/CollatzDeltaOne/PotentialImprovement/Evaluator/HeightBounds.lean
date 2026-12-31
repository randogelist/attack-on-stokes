import CollatzDeltaOne.PotentialImprovement.Evaluator.Retained
import CollatzDeltaOne.PotentialImprovement.Spine.FixedProduct

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem betaClass_sound (m d : ℕ) (h : 0 < heightMass m 0) :
    (heightMass m d : ℝ)/heightMass m 0 ≤ (betaClass m d : ℝ)/P :=
  ratioUp_sound P _ _ (by decide) h

theorem betaUpper_sound (m d : ℕ) (hm : m < 3)
    (h : 0 < heightMass m 0) :
    (heightMass m d : ℝ)/heightMass m 0 ≤ (betaUpper d : ℝ)/P := by
  apply (betaClass_sound m d h).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hn : betaClass m d ≤ betaUpper d := by
    unfold betaUpper
    have hh : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hh with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  exact_mod_cast hn

theorem priceDifference_sound (d : ℕ) :
    (priceDifference d : ℝ)/P ≤
      if d = 21 then (933032991536 : ℝ)^d/(10^12)^d
      else (933032991536 : ℝ)^d*(10^12-933032991536)/(10^12)^(d+1) := by
  unfold priceDifference
  split <;> rename_i h
  · have hh := ratioDown_sound P (933032991536^d) ((10^12)^d)
      (by decide) (by positivity)
    norm_num [ratioDown] at hh ⊢
    exact hh
  · have hh := ratioDown_sound P (933032991536^d*(10^12-933032991536))
      ((10^12)^(d+1)) (by decide) (by positivity)
    norm_num [ratioDown, Nat.mul_assoc] at hh ⊢
    exact hh

end CollatzDeltaOne.PotentialImprovement.Evaluator
