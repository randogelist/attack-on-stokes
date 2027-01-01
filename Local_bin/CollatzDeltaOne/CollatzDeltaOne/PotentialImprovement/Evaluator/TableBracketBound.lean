import CollatzDeltaOne.PotentialImprovement.Evaluator.TableAnalytic
import CollatzDeltaOne.PotentialImprovement.Spine.BracketConstants

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem tableBracketBound (K : ℕ) (hK : 0 < K) (i : Fin fastTable.length) :
    ((342*512*10000*(fastTable.get i).1-1087417292*fUp K : ℕ) : ℝ) /
      (10^10*512*(P:ℝ)) ≤
      max 0 (tableBracket i-tableLoss*analyticF normD ((K:ℝ)/1000000)) := by
  rw [bracketConstants P _ _ (by decide)]
  have hf := (analyticEnclosure K hK).2.2
  have hc := mul_le_mul_of_nonneg_left hf tableLoss_nonneg
  apply max_le_max le_rfl
  unfold tableBracket tableLoss at *
  have hp : (P:ℝ) ≠ 0 := by norm_num [P]
  have he : (342:ℝ)/10^6*((fastTable.get i).1/P) =
      342*((fastTable.get i).1:ℝ)/(1000000*P) := by
    field_simp [hp] <;> ring
  rw [he]
  linarith

end CollatzDeltaOne.PotentialImprovement.Evaluator
