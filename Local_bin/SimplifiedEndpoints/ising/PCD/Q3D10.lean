import PCD.Q3Certificate

namespace PCD

/-- Rigorous rational enclosure of the q=3 square-loop formula at d=10. -/
theorem q3_d10_enclosure : rat 2681001507 20000000000 < pSquare 10 ∧ pSquare 10 < rat 6702503779 50000000000 := by
  apply SquareLoop.enclosure
    (deltaLo := rat 2500439 2500000000) (deltaHi := rat 10001757 10000000000)
    (eL := rat 10010006759 10000000000) (eU := rat 10010006761 10000000000) root2_d10_bounds <;>
    norm_num [SquareLoop.exponentAt, SquareLoop.probability, SquareLoop.bond,
      SquareLoop.taylor7, rat, Finset.sum_range_succ, Nat.factorial]

/-- The analytic square-loop q=3 prediction at d=10 rounds to 8 decimals. -/
theorem q3_d10_rounds8 : roundsTo8Real (pSquare 10) 13405008 := by
  exact SquareLoop.rounds_of_enclosure q3_d10_enclosure (by norm_num [rat]) (by norm_num [rat])

end PCD
