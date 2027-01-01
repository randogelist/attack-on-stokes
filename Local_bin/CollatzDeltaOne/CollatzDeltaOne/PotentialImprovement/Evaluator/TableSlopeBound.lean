import CollatzDeltaOne.PotentialImprovement.Evaluator.TableActiveBound
import CollatzDeltaOne.PotentialImprovement.Spine.SlopeFloorSound
import CollatzDeltaOne.PotentialImprovement.Spine.WeightedSlope

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem tableSlopeBound (K : ℕ) (hK : 0 < K) :
    ((fixedPoint K).2.2.2 : ℝ)/P ≤ tableSlope ((K:ℝ)/1000000) := by
  let k : ℝ := (K:ℝ)/1000000
  let W := CollatzDeltaOne.PotentialImprovement.heightActive (1087417292*fUp K) fastTable
  have hk : 0 < k := by dsimp [k]; positivity
  have he := analyticEnclosure K hK
  have hu := analyticU_pos normC k normC_pos hk
  have hup : 0 < (uUp K : ℝ)/P := hu.trans_le he.1.2
  have hn : 0 < uUp K := by
    by_contra h
    have hz : uUp K = 0 := by omega
    simp [hz] at hup
  rw [fixedPointDecompose]
  change ((512*1087417292*fDown K*W*1000000/(10^10*33*K*uUp K) : ℕ):ℝ)/P ≤ _
  apply (slopeFloorScale P (fDown K) W K (uUp K) (by decide) hK hn).trans
  have h := weightedSlope tableLoss ((fDown K:ℝ)/P) (analyticF normD k)
    (analyticU normC k) ((uUp K:ℝ)/P) k
    ((2^18:ℝ)*(W:ℝ)/P)
    (∑ i : Fin fastTable.length, if 0 < tableBracket i-tableLoss*analyticF normD k then tableWeight i else 0)
    tableLoss_nonneg (by positivity) he.2.1 hu he.1.2 hk (by positivity)
    (tableActiveWeight K hK)
  calc
    _ = tableLoss*((fDown K:ℝ)/P)*((2^18:ℝ)*(W:ℝ)/P)/(33*k*((uUp K:ℝ)/P)) := by
      unfold tableLoss
      dsimp [k]
      ring
    _ ≤ _ := h
    _ = _ := by
      unfold tableSlope retainedSlope tableIndices analyticSlope
      rw [Finset.mul_sum]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      split <;> simp_all <;> ring

end CollatzDeltaOne.PotentialImprovement.Evaluator
