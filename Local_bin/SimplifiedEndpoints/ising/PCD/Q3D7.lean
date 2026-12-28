import PCD.Q3Certificate

namespace PCD

/-- Rigorous rational enclosure of the q=3 square-loop formula at d=7. -/
theorem q3_d7_enclosure : rat 18902489253 100000000000 < pSquare 7 ∧ pSquare 7 < rat 18902489267 100000000000 := by
  apply SquareLoop.enclosure
    (deltaLo := rat 15417199 5000000000) (deltaHi := rat 30834399 10000000000)
    (eL := rat 156732531 156250000) (eU := rat 5015440993 5000000000) root2_d7_bounds <;>
    norm_num [SquareLoop.exponentAt, SquareLoop.probability, SquareLoop.bond,
      SquareLoop.taylor7, rat, Finset.sum_range_succ, Nat.factorial]

/-- The analytic square-loop q=3 prediction at d=7 rounds to 8 decimals. -/
theorem q3_d7_rounds8 : roundsTo8Real (pSquare 7) 18902489 := by
  exact SquareLoop.rounds_of_enclosure q3_d7_enclosure (by norm_num [rat]) (by norm_num [rat])

end PCD
