import CollatzDeltaOne.PotentialImprovement.Evaluator.Adaptive

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
theorem adaptiveRegion0 : adaptiveBlock 675000 5 1000 = 45765757593808713961265824 := by decide

end CollatzDeltaOne.PotentialImprovement.Evaluator
