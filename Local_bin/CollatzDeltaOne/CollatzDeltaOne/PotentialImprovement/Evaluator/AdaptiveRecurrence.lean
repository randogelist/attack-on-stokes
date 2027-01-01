import CollatzDeltaOne.PotentialImprovement.Evaluator.Adaptive

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem adaptiveFoldInvariant (K step n : ℕ) :
    ((List.range n).foldl
      (fun (a : (ℕ × ℕ × ℕ × ℕ) × ℕ) j =>
        let next := fixedPoint (K+step*(j+1))
        (next,a.2+fixedContribution a.1 next))
      (fixedPoint K,0)).1 = fixedPoint (K+step*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    rfl

theorem adaptiveBlock_succ (K step n : ℕ) :
    adaptiveBlock K step (n+1) =
      adaptiveBlock K step n +
        fixedContribution (fixedPoint (K+step*n))
          (fixedPoint (K+step*(n+1))) := by
  unfold adaptiveBlock
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [adaptiveFoldInvariant]

end CollatzDeltaOne.PotentialImprovement.Evaluator
