import CollatzDeltaOne.PotentialImprovement.Evaluator.Adaptive

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
theorem adaptiveRegion3 : adaptiveBlock 705000 50 300 = 14580862721323482530245104 := by decide

end CollatzDeltaOne.PotentialImprovement.Evaluator
