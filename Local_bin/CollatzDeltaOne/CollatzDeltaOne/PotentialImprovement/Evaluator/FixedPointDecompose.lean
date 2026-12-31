import CollatzDeltaOne.PotentialImprovement.Evaluator.FixedContribution
import CollatzDeltaOne.PotentialImprovement.Spine.HeightFold

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem fixedPointDecompose (K : ℕ) :
    fixedPoint K =
      (uDown K, uUp K,
       2^18 * CollatzDeltaOne.PotentialImprovement.heightMass
         (1087417292*fUp K) fastTable / (10^10*512*P),
       512*1087417292*fDown K *
         CollatzDeltaOne.PotentialImprovement.heightActive
           (1087417292*fUp K) fastTable * 1000000 /
         (10^10*33*K*uUp K)) := by
  unfold fixedPoint
  change
    (uDown K, uUp K,
      2^18*(heightFold (1087417292*fUp K) fastTable (0,0)).1 /
        (10^10*512*P),
      512*1087417292*fDown K *
        (heightFold (1087417292*fUp K) fastTable (0,0)).2 *
        1000000/(10^10*33*K*uUp K)) = _
  rw [heightFold_decompose]
  simp only [Nat.zero_add]

end CollatzDeltaOne.PotentialImprovement.Evaluator
