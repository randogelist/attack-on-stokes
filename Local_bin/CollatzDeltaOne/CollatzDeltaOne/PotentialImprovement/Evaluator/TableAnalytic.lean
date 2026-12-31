import CollatzDeltaOne.PotentialImprovement.Evaluator.AnalyticEnclosure
import CollatzDeltaOne.PotentialImprovement.Evaluator.FixedPointDecompose
import CollatzDeltaOne.PotentialImprovement.Spine.ConcreteRetainedTangent

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

def tableIndices : Finset (Fin fastTable.length) := Finset.univ

noncomputable def tableWeight (i : Fin fastTable.length) : ℝ :=
  (2^18 : ℝ)*(fastTable.get i).2/P

noncomputable def tableBracket (i : Fin fastTable.length) : ℝ :=
  342*((fastTable.get i).1 : ℝ)/(1000000*P)

noncomputable def tableLoss : ℝ := 1087417292/(512*10^10)

noncomputable def tableMass : ℝ → ℝ :=
  retainedMass tableIndices tableWeight tableBracket tableLoss normD

noncomputable def tableSlope : ℝ → ℝ :=
  retainedSlope tableIndices tableWeight tableBracket tableLoss normC normD

theorem tableWeight_nonneg (i : Fin fastTable.length) :
    0 ≤ tableWeight i := by
  unfold tableWeight
  positivity

theorem tableLoss_nonneg : 0 ≤ tableLoss := by
  unfold tableLoss
  norm_num

end CollatzDeltaOne.PotentialImprovement.Evaluator
