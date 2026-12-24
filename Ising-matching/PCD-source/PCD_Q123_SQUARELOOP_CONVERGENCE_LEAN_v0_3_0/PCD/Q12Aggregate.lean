import PCD.Q1D3
import PCD.Q1D4
import PCD.Q1D5
import PCD.Q1D6
import PCD.Q1D7
import PCD.Q1D8
import PCD.Q1D9
import PCD.Q1D10
import PCD.Q1D11
import PCD.Q2D3
import PCD.Q2D4
import PCD.Q2D5
import PCD.Q2D6
import PCD.Q2D7
import PCD.Q2D8
import PCD.Q2D9
import PCD.Q2D10
import PCD.Q2D11

namespace PCD

noncomputable section

theorem q1_all_d3_to_d11_round_to_8 :
    roundsTo8Real (pSquare12 3 1) 23029777 ∧
    roundsTo8Real (pSquare12 4 1) 15166422 ∧
    roundsTo8Real (pSquare12 5 1) 11453707 ∧
    roundsTo8Real (pSquare12 6 1) 9250619 ∧
    roundsTo8Real (pSquare12 7 1) 7776476 ∧
    roundsTo8Real (pSquare12 8 1) 6715134 ∧
    roundsTo8Real (pSquare12 9 1) 5912197 ∧
    roundsTo8Real (pSquare12 10 1) 5282525 ∧
    roundsTo8Real (pSquare12 11 1) 4775014 := by
  exact ⟨q1_d3_rounds8, q1_d4_rounds8, q1_d5_rounds8, q1_d6_rounds8, q1_d7_rounds8, q1_d8_rounds8, q1_d9_rounds8, q1_d10_rounds8, q1_d11_rounds8⟩

/-- The frozen q=1 decimal table is certified for the square-loop model. -/
theorem Q1_SQUARELOOP_8DIGIT_CERTIFIED :
    roundsTo8Real (pSquare12 3 1) 23029777 ∧
    roundsTo8Real (pSquare12 4 1) 15166422 ∧
    roundsTo8Real (pSquare12 5 1) 11453707 ∧
    roundsTo8Real (pSquare12 6 1) 9250619 ∧
    roundsTo8Real (pSquare12 7 1) 7776476 ∧
    roundsTo8Real (pSquare12 8 1) 6715134 ∧
    roundsTo8Real (pSquare12 9 1) 5912197 ∧
    roundsTo8Real (pSquare12 10 1) 5282525 ∧
    roundsTo8Real (pSquare12 11 1) 4775014 := q1_all_d3_to_d11_round_to_8

theorem q2_all_d3_to_d11_round_to_8 :
    roundsTo8Real (pSquare12 3 2) 35358557 ∧
    roundsTo8Real (pSquare12 4 2) 25663424 ∧
    roundsTo8Real (pSquare12 5 2) 20275242 ∧
    roundsTo8Real (pSquare12 6 2) 16800244 ∧
    roundsTo8Real (pSquare12 7 2) 14358079 ∧
    roundsTo8Real (pSquare12 8 2) 12542517 ∧
    roundsTo8Real (pSquare12 9 2) 11137696 ∧
    roundsTo8Real (pSquare12 10 2) 10017462 ∧
    roundsTo8Real (pSquare12 11 2) 9102846 := by
  exact ⟨q2_d3_rounds8, q2_d4_rounds8, q2_d5_rounds8, q2_d6_rounds8, q2_d7_rounds8, q2_d8_rounds8, q2_d9_rounds8, q2_d10_rounds8, q2_d11_rounds8⟩

/-- The frozen q=2 decimal table is certified for the square-loop model. -/
theorem Q2_SQUARELOOP_8DIGIT_CERTIFIED :
    roundsTo8Real (pSquare12 3 2) 35358557 ∧
    roundsTo8Real (pSquare12 4 2) 25663424 ∧
    roundsTo8Real (pSquare12 5 2) 20275242 ∧
    roundsTo8Real (pSquare12 6 2) 16800244 ∧
    roundsTo8Real (pSquare12 7 2) 14358079 ∧
    roundsTo8Real (pSquare12 8 2) 12542517 ∧
    roundsTo8Real (pSquare12 9 2) 11137696 ∧
    roundsTo8Real (pSquare12 10 2) 10017462 ∧
    roundsTo8Real (pSquare12 11 2) 9102846 := q2_all_d3_to_d11_round_to_8

/-- All eighteen q=1,2 dimensional evaluations have certified nearest rounding. -/
theorem Q12_SQUARELOOP_8DIGIT_CERTIFIED :
    roundsTo8Real (pSquare12 3 1) 23029777 ∧
    roundsTo8Real (pSquare12 4 1) 15166422 ∧
    roundsTo8Real (pSquare12 5 1) 11453707 ∧
    roundsTo8Real (pSquare12 6 1) 9250619 ∧
    roundsTo8Real (pSquare12 7 1) 7776476 ∧
    roundsTo8Real (pSquare12 8 1) 6715134 ∧
    roundsTo8Real (pSquare12 9 1) 5912197 ∧
    roundsTo8Real (pSquare12 10 1) 5282525 ∧
    roundsTo8Real (pSquare12 11 1) 4775014 ∧
    roundsTo8Real (pSquare12 3 2) 35358557 ∧
    roundsTo8Real (pSquare12 4 2) 25663424 ∧
    roundsTo8Real (pSquare12 5 2) 20275242 ∧
    roundsTo8Real (pSquare12 6 2) 16800244 ∧
    roundsTo8Real (pSquare12 7 2) 14358079 ∧
    roundsTo8Real (pSquare12 8 2) 12542517 ∧
    roundsTo8Real (pSquare12 9 2) 11137696 ∧
    roundsTo8Real (pSquare12 10 2) 10017462 ∧
    roundsTo8Real (pSquare12 11 2) 9102846 := by
  exact ⟨q1_d3_rounds8, q1_d4_rounds8, q1_d5_rounds8, q1_d6_rounds8, q1_d7_rounds8, q1_d8_rounds8, q1_d9_rounds8, q1_d10_rounds8, q1_d11_rounds8, q2_d3_rounds8, q2_d4_rounds8, q2_d5_rounds8, q2_d6_rounds8, q2_d7_rounds8, q2_d8_rounds8, q2_d9_rounds8, q2_d10_rounds8, q2_d11_rounds8⟩

end
end PCD
