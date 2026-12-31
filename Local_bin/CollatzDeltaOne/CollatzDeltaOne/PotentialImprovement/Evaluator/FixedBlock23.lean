import CollatzDeltaOne.PotentialImprovement.Evaluator.FixedBatch250

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem fixedBlock23 : fixedBlock 685000 1000 = 88317143544976691071021354 := by decide

end CollatzDeltaOne.PotentialImprovement.Evaluator
