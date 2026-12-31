import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion0
import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion1
import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion2
import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion3
import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion4

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem adaptiveAggregate :
    adaptiveTotal = 363105927491746081991908612 := by
  simp only [adaptiveTotal, adaptiveRegions, List.map_cons, List.map_nil,
    Prod.fst, Prod.snd, List.sum_cons, List.sum_nil]
  rw [adaptiveRegion0, adaptiveRegion1, adaptiveRegion2,
    adaptiveRegion3, adaptiveRegion4]
  norm_num

theorem adaptiveMargin :
    363105920000000000000000000 ≤ adaptiveTotal := by
  rw [adaptiveAggregate]
  norm_num

end CollatzDeltaOne.PotentialImprovement.Evaluator
