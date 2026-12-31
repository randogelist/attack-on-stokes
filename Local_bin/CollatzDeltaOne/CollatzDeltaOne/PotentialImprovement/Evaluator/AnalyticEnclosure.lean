import CollatzDeltaOne.PotentialImprovement.Evaluator.UProductEquivalence
import CollatzDeltaOne.PotentialImprovement.Evaluator.FProductEquivalence
import CollatzDeltaOne.PotentialImprovement.Evaluator.RowDenominators

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem analyticEnclosure (K : ℕ) (hK : 0 < K) :
    ((uDown K : ℝ)/P ≤ analyticU normC ((K:ℝ)/1000000) ∧
     analyticU normC ((K:ℝ)/1000000) ≤ (uUp K : ℝ)/P) ∧
    ((fDown K : ℝ)/P ≤ analyticF normD ((K:ℝ)/1000000) ∧
     analyticF normD ((K:ℝ)/1000000) ≤ (fUp K : ℝ)/P) := by
  have hu := uEnclosure K (uRows_den_pos K)
  have hf := fEnclosure K (fRows_den_pos K hK)
  rw [uProductEquivalence K hK] at hu
  rw [fProductEquivalence K hK] at hf
  exact ⟨hu,hf⟩

end CollatzDeltaOne.PotentialImprovement.Evaluator
