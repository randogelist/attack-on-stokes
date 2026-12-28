import PCD.Q3Certificate

namespace PCD

/-- Rigorous rational enclosure of the q=3 square-loop formula at d=8. -/
theorem q3_d8_enclosure : rat 16627150159 100000000000 < pSquare 8 ∧ pSquare 8 < rat 8313575087 50000000000 := by
  apply SquareLoop.enclosure
    (deltaLo := rat 20182213 10000000000) (deltaHi := rat 10091107 5000000000)
    (eL := rat 313131331 312500000) (eU := rat 5010101297 5000000000) root2_d8_bounds <;>
    norm_num [SquareLoop.exponentAt, SquareLoop.probability, SquareLoop.bond,
      SquareLoop.taylor7, rat, Finset.sum_range_succ, Nat.factorial]

/-- The analytic square-loop q=3 prediction at d=8 rounds to 8 decimals. -/
theorem q3_d8_rounds8 : roundsTo8Real (pSquare 8) 16627150 := by
  exact SquareLoop.rounds_of_enclosure q3_d8_enclosure (by norm_num [rat]) (by norm_num [rat])

end PCD
