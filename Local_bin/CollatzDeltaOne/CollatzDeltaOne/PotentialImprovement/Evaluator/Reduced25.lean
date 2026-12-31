import CollatzDeltaOne.PotentialImprovement.Evaluator.Reduced

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

def reduced25 : ℕ := blockSum 21000 25000

theorem reduced25Grid :
    21000 + 25000 ≤ (66000 : ℕ) := by decide

theorem reduced25Candidate :
    (363105905984828101108990523 : ℕ) <
      363106025455052944486378199 := by norm_num

end CollatzDeltaOne.PotentialImprovement.Evaluator
