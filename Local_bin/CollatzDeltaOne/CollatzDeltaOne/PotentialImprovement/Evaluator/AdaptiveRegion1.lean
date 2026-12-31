import CollatzDeltaOne.PotentialImprovement.Evaluator.Adaptive

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
theorem adaptiveRegion1 : adaptiveBlock 680000 10 1500 = 253731383558493275034176069 := by decide

end CollatzDeltaOne.PotentialImprovement.Evaluator
