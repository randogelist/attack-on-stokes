import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion0
import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion1
import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion2
import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion3
import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion4

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem adaptiveAggregate :
    adaptiveTotal = 363105927491746081991908612 := by
  change adaptiveBlock 675000 5 1000 +
    (adaptiveBlock 680000 10 1500 +
    (adaptiveBlock 695000 20 500 +
    (adaptiveBlock 705000 50 300 +
    (adaptiveBlock 720000 100 1050 + 0)))) = _
  rw [adaptiveRegion0, adaptiveRegion1, adaptiveRegion2,
    adaptiveRegion3, adaptiveRegion4]
  norm_num

theorem adaptiveMargin :
    363105920000000000000000000 ≤ adaptiveTotal := by
  rw [adaptiveAggregate]
  norm_num

end CollatzDeltaOne.PotentialImprovement.Evaluator
