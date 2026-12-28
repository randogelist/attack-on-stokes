import PCD.Q3Certificate

namespace PCD

/-- Rigorous rational enclosure of the q=3 square-loop formula at d=11. -/
theorem q3_d11_enclosure : rat 12221782003 100000000000 < pSquare 11 ∧ pSquare 11 < rat 12221782027 100000000000 := by
  apply SquareLoop.enclosure
    (deltaLo := rat 7425743 10000000000) (deltaHi := rat 1485149 2000000000)
    (eL := rat 20014857 20000000) (eU := rat 10007428503 10000000000) root2_d11_bounds <;>
    norm_num [SquareLoop.exponentAt, SquareLoop.probability, SquareLoop.bond,
      SquareLoop.taylor7, rat, Finset.sum_range_succ, Nat.factorial]

/-- The analytic square-loop q=3 prediction at d=11 rounds to 8 decimals. -/
theorem q3_d11_rounds8 : roundsTo8Real (pSquare 11) 12221782 := by
  exact SquareLoop.rounds_of_enclosure q3_d11_enclosure (by norm_num [rat]) (by norm_num [rat])

end PCD
