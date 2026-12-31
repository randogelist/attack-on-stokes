import CollatzDeltaOne.PotentialImprovement.Spine.RetainedTangent

namespace CollatzDeltaOne.PotentialImprovement

theorem weightedTangent {ι : Type*} (s : Finset ι)
    (w f g m : ι → ℝ) (d : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : ∀ i ∈ s, f i + m i*d ≤ g i) :
    (∑ i ∈ s, w i*f i) + (∑ i ∈ s, w i*m i)*d ≤
      ∑ i ∈ s, w i*g i := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (ht i hi) (hw i hi)
  calc
    w i*f i + w i*m i*d = w i*(f i+m i*d) := by ring
    _ ≤ w i*g i := h

end CollatzDeltaOne.PotentialImprovement
