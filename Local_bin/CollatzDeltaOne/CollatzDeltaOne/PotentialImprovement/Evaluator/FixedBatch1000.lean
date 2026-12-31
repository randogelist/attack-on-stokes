import CollatzDeltaOne.PotentialImprovement.Evaluator.FixedBatch250

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem batch1000Regression : fixedBlock 680000 1000 = 110483996471681567745555255 := by decide

end CollatzDeltaOne.PotentialImprovement.Evaluator
