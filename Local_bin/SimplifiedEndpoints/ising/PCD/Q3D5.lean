import PCD.Q3Certificate

namespace PCD

/-- Rigorous rational enclosure of the q=3 square-loop formula at d=5. -/
theorem q3_d5_enclosure : rat 26065060823 100000000000 < pSquare 5 ∧ pSquare 5 < rat 26065060841 100000000000 := by
  apply SquareLoop.enclosure
    (deltaLo := rat 45548999 5000000000) (deltaHi := rat 91097999 10000000000)
    (eL := rat 10091514203 10000000000) (eU := rat 2018302841 2000000000) root2_d5_bounds <;>
    norm_num [SquareLoop.exponentAt, SquareLoop.probability, SquareLoop.bond,
      SquareLoop.taylor7, rat, Finset.sum_range_succ, Nat.factorial]

/-- The analytic square-loop q=3 prediction at d=5 rounds to 8 decimals. -/
theorem q3_d5_rounds8 : roundsTo8Real (pSquare 5) 26065061 := by
  exact SquareLoop.rounds_of_enclosure q3_d5_enclosure (by norm_num [rat]) (by norm_num [rat])

end PCD
