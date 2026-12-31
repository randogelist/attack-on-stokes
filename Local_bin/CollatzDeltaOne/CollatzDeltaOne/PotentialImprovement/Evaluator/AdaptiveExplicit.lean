import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion0
import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion1
import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion2
import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion3
import CollatzDeltaOne.PotentialImprovement.Evaluator.AdaptiveRegion4

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem regionArithmetic (a b c d e : ℕ)
    (ha : a = 45765757593808713961265824)
    (hb : b = 253731383558493275034176069)
    (hc : c = 47062491808837932194971208)
    (hd : d = 14580862721323482530245104)
    (he : e = 1965431809282678271250407) :
    363105920000000000000000000 ≤ a+b+c+d+e := by
  rw [ha,hb,hc,hd,he]
  norm_num

theorem adaptiveExplicit :
    363105920000000000000000000 ≤
      adaptiveBlock 675000 5 1000 +
      adaptiveBlock 680000 10 1500 +
      adaptiveBlock 695000 20 500 +
      adaptiveBlock 705000 50 300 +
      adaptiveBlock 720000 100 1050 :=
  regionArithmetic _ _ _ _ _
    adaptiveRegion0 adaptiveRegion1 adaptiveRegion2
    adaptiveRegion3 adaptiveRegion4

end CollatzDeltaOne.PotentialImprovement.Evaluator
