import PCD.Q3Certificate

namespace PCD

/-- Rigorous rational enclosure of the q=3 square-loop formula at d=9. -/
theorem q3_d9_enclosure : rat 3710660897 25000000000 < pSquare 9 ∧ pSquare 9 < rat 14842643611 100000000000 := by
  apply SquareLoop.enclosure
    (deltaLo := rat 13920269 10000000000) (deltaHi := rat 1392027 1000000000)
    (eL := rat 5006964981 5000000000) (eU := rat 2503482491 2500000000) root2_d9_bounds <;>
    norm_num [SquareLoop.exponentAt, SquareLoop.probability, SquareLoop.bond,
      SquareLoop.taylor7, rat, Finset.sum_range_succ, Nat.factorial]

/-- The analytic square-loop q=3 prediction at d=9 rounds to 8 decimals. -/
theorem q3_d9_rounds8 : roundsTo8Real (pSquare 9) 14842644 := by
  exact SquareLoop.rounds_of_enclosure q3_d9_enclosure (by norm_num [rat]) (by norm_num [rat])

end PCD
