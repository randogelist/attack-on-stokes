import CollatzDeltaOne.PotentialImprovement.Evaluator.Adaptive

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
theorem adaptiveRegion2 : adaptiveBlock 695000 20 500 = 47062491808837932194971208 := by decide

end CollatzDeltaOne.PotentialImprovement.Evaluator
