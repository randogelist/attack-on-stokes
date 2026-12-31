import CollatzDeltaOne.PotentialImprovement.Evaluator.FixedPilotRegression

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

def fixedBlock (K count : ℕ) : ℕ :=
  ((List.range count).foldl
    (fun (a : (ℕ × ℕ × ℕ × ℕ) × ℕ) j =>
      let next := fixedPoint (K+5*(j+1))
      (next,a.2+fixedContribution a.1 next))
    (fixedPoint K,0)).2

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem batch250Regression : fixedBlock 680000 250 = 26823159433331644371561680 := by decide

end CollatzDeltaOne.PotentialImprovement.Evaluator
