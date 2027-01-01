import CollatzDeltaOne.PotentialImprovement.Evaluator.TableBracketBound
import CollatzDeltaOne.PotentialImprovement.Spine.IndexedHeightSum
import CollatzDeltaOne.PotentialImprovement.Spine.RetainedFloorSound

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem tableMassBound (K : ℕ) (hK : 0 < K) :
    ((fixedPoint K).2.2.1 : ℝ)/P ≤ tableMass ((K:ℝ)/1000000) := by
  let L := 1087417292*fUp K
  rw [fixedPointDecompose]
  change ((2^18*CollatzDeltaOne.PotentialImprovement.heightMass L fastTable /
    (10^10*512*P) : ℕ) : ℝ)/P ≤ _
  apply (retainedFloorScale P _ (by decide)).trans
  rw [indexedHeightMass]
  push_cast
  unfold tableMass retainedMass tableIndices
  calc
    _ = ∑ i : Fin fastTable.length,
      tableWeight i * (((342*512*10000*(fastTable.get i).1-L : ℕ) : ℝ) /
        (10^10*512*(P:ℝ))) := by
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      unfold tableWeight
      have hp : (P:ℝ) ≠ 0 := by positivity
      field_simp [hp] <;> ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (tableBracketBound K hK i) (tableWeight_nonneg i)

end CollatzDeltaOne.PotentialImprovement.Evaluator
