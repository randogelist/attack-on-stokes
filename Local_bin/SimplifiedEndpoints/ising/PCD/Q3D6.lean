import PCD.Q3Certificate

namespace PCD

/-- Rigorous rational enclosure of the q=3 square-loop formula at d=6. -/
theorem q3_d6_enclosure : rat 21906526469 100000000000 < pSquare 6 ∧ pSquare 6 < rat 10953263241 50000000000 := by
  apply SquareLoop.enclosure
    (deltaLo := rat 25249843 5000000000) (deltaHi := rat 6312461 1250000000)
    (eL := rat 10050627411 10000000000) (eU := rat 5025313707 5000000000) root2_d6_bounds <;>
    norm_num [SquareLoop.exponentAt, SquareLoop.probability, SquareLoop.bond,
      SquareLoop.taylor7, rat, Finset.sum_range_succ, Nat.factorial]

/-- The analytic square-loop q=3 prediction at d=6 rounds to 8 decimals. -/
theorem q3_d6_rounds8 : roundsTo8Real (pSquare 6) 21906526 := by
  exact SquareLoop.rounds_of_enclosure q3_d6_enclosure (by norm_num [rat]) (by norm_num [rat])

end PCD
