import CollatzDeltaOne.PotentialImprovement.Evaluator.TableBracketBound
import CollatzDeltaOne.PotentialImprovement.Spine.IndexedHeightSum

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem tableActiveSound (K : ℕ) (hK : 0 < K) (i : Fin fastTable.length)
    (hi : 0 < 342*512*10000*(fastTable.get i).1-1087417292*fUp K) :
    0 < tableBracket i-tableLoss*analyticF normD ((K:ℝ)/1000000) := by
  have hp : 0 < ((342*512*10000*(fastTable.get i).1-1087417292*fUp K : ℕ) : ℝ) := by
    exact_mod_cast hi
  have hq : 0 < ((342*512*10000*(fastTable.get i).1-1087417292*fUp K : ℕ) : ℝ) /
      (10^10*512*(P:ℝ)) := by positivity
  have h := hq.trans_le (tableBracketBound K hK i)
  by_contra hn
  rw [max_eq_left (le_of_not_gt hn)] at h
  exact (lt_irrefl 0) h

theorem tableActiveWeight (K : ℕ) (hK : 0 < K) :
    (2^18:ℝ)*(CollatzDeltaOne.PotentialImprovement.heightActive
      (1087417292*fUp K) fastTable : ℝ)/P ≤
    ∑ i : Fin fastTable.length,
      if 0 < tableBracket i-tableLoss*analyticF normD ((K:ℝ)/1000000)
      then tableWeight i else 0 := by
  rw [indexedHeightActive]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : 0 < 342*512*10000*(fastTable.get i).1-1087417292*fUp K
  · simp only [if_pos h, if_pos (tableActiveSound K hK i h), tableWeight]
  · simp only [if_neg h, Nat.cast_zero, mul_zero, zero_div]
    split
    · exact tableWeight_nonneg i
    · exact le_rfl

end CollatzDeltaOne.PotentialImprovement.Evaluator
