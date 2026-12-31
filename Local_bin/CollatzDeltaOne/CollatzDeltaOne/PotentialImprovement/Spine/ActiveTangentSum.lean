import CollatzDeltaOne.PotentialImprovement.Spine.WeightedTangent

namespace CollatzDeltaOne.PotentialImprovement

theorem activeTangentSum {ι : Type*} (s : Finset ι)
    (w B : ι → ℝ) (c F0 F1 m d : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hF : F1 ≤ F0-m*d)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i*max 0 (B i-c*F0)) +
      (∑ i ∈ s, w i*(if 0 < B i-c*F0 then c*m else 0))*d ≤
      ∑ i ∈ s, w i*max 0 (B i-c*F1) := by
  classical
  apply weightedTangent
  · exact hw
  · intro i hi
    by_cases ha : 0 < B i-c*F0
    · rw [if_pos ha]
      exact retainedTangent c (B i) F0 F1 m d hc hd hF ha.le
    · rw [if_neg ha, zero_mul, add_zero]
      exact inactiveTangent c (B i) F0 F1 (le_of_not_gt ha)

end CollatzDeltaOne.PotentialImprovement
