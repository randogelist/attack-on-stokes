import PCD.Q3Certificate

namespace PCD

/-- Rigorous rational enclosure of the q=3 square-loop formula at d=4. -/
theorem q3_d4_enclosure : rat 16116787993 50000000000 < pSquare 4 ∧ pSquare 4 < rat 3223357601 10000000000 := by
  apply SquareLoop.enclosure
    (deltaLo := rat 4741247 250000000) (deltaHi := rat 94824941 5000000000)
    (eL := rat 1273932457 1250000000) (eU := rat 10191459659 10000000000) root2_d4_bounds <;>
    norm_num [SquareLoop.exponentAt, SquareLoop.probability, SquareLoop.bond,
      SquareLoop.taylor7, rat, Finset.sum_range_succ, Nat.factorial]

/-- The analytic square-loop q=3 prediction at d=4 rounds to 8 decimals. -/
theorem q3_d4_rounds8 : roundsTo8Real (pSquare 4) 32233576 := by
  exact SquareLoop.rounds_of_enclosure q3_d4_enclosure (by norm_num [rat]) (by norm_num [rat])

end PCD
