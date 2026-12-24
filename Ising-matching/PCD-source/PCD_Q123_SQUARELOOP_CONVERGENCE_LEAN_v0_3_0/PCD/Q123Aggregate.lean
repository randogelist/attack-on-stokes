import PCD.Q12Aggregate
import PCD.Q3Aggregate
import PCD.Q123Family

namespace PCD

noncomputable section

/-- Display values for the defined analytic models, in units of 10^(-8). -/
def squareDisplay8 (d q : Nat) : Nat :=
  match q, d with
  | 1, 3 => 23029777
  | 1, 4 => 15166422
  | 1, 5 => 11453707
  | 1, 6 => 9250619
  | 1, 7 => 7776476
  | 1, 8 => 6715134
  | 1, 9 => 5912197
  | 1, 10 => 5282525
  | 1, 11 => 4775014
  | 2, 3 => 35358557
  | 2, 4 => 25663424
  | 2, 5 => 20275242
  | 2, 6 => 16800244
  | 2, 7 => 14358079
  | 2, 8 => 12542517
  | 2, 9 => 11137696
  | 2, 10 => 10017462
  | 2, 11 => 9102846
  | 3, 3 => 42473310
  | 3, 4 => 32233576
  | 3, 5 => 26065061
  | 3, 6 => 21906526
  | 3, 7 => 18902489
  | 3, 8 => 16627150
  | 3, 9 => 14842644
  | 3, 10 => 13405008
  | 3, 11 => 12221782
  | _, _ => 0

/-- Every row in the combined q=1,2,3 grid has the stated nearest rounding. -/
theorem Q123_SQUARELOOP_8DIGIT_CERTIFIED
    (d q : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq3 : q ≤ 3) :
    roundsTo8Real (pSquareFamily d q) (squareDisplay8 d q) := by
  interval_cases q
  · interval_cases d
    · exact q1_d3_rounds8
    · exact q1_d4_rounds8
    · exact q1_d5_rounds8
    · exact q1_d6_rounds8
    · exact q1_d7_rounds8
    · exact q1_d8_rounds8
    · exact q1_d9_rounds8
    · exact q1_d10_rounds8
    · exact q1_d11_rounds8
  · interval_cases d
    · exact q2_d3_rounds8
    · exact q2_d4_rounds8
    · exact q2_d5_rounds8
    · exact q2_d6_rounds8
    · exact q2_d7_rounds8
    · exact q2_d8_rounds8
    · exact q2_d9_rounds8
    · exact q2_d10_rounds8
    · exact q2_d11_rounds8
  · interval_cases d
    · exact q3_d3_rounds8
    · exact q3_d4_rounds8
    · exact q3_d5_rounds8
    · exact q3_d6_rounds8
    · exact q3_d7_rounds8
    · exact q3_d8_rounds8
    · exact q3_d9_rounds8
    · exact q3_d10_rounds8
    · exact q3_d11_rounds8

end
end PCD
