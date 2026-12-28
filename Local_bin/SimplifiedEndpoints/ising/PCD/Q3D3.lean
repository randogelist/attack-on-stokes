import PCD.Q3Certificate

namespace PCD

/-- Rigorous rational enclosure of the q=3 square-loop formula at d=3. -/
theorem q3_d3_enclosure : rat 21236655087 50000000000 < pSquare 3 ∧ pSquare 3 < rat 42473310191 100000000000 := by
  apply SquareLoop.enclosure
    (deltaLo := rat 99717261 2000000000) (deltaHi := rat 124646577 2500000000)
    (eL := rat 2627806223 2500000000) (eU := rat 164237889 156250000) root2_d3_bounds <;>
    norm_num [SquareLoop.exponentAt, SquareLoop.probability, SquareLoop.bond,
      SquareLoop.taylor7, rat, Finset.sum_range_succ, Nat.factorial]

/-- The analytic square-loop q=3 prediction at d=3 rounds to 8 decimals. -/
theorem q3_d3_rounds8 : roundsTo8Real (pSquare 3) 42473310 := by
  exact SquareLoop.rounds_of_enclosure q3_d3_enclosure (by norm_num [rat]) (by norm_num [rat])

end PCD
