import CollatzDeltaOne.PotentialImprovement.Evaluator.Adaptive

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
theorem adaptiveRegion4 : adaptiveBlock 720000 100 1050 = 1965431809282678271250407 := by decide

end CollatzDeltaOne.PotentialImprovement.Evaluator
