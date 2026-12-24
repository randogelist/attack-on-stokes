import PCD.Q12BaseBounds

namespace PCD

noncomputable section

/-- Exact rational enclosure of the q=1 square-loop model at d=4.
The proof uses only log(2) bounds, finite Taylor sums, and rational arithmetic. -/
theorem q1_d4_enclosure :
    rat 15166421729 100000000000 < pSquare12 4 1 ∧
    pSquare12 4 1 < rat 1516642173 10000000000 := by
  rcases log_two_bounds with ⟨hlogL, hlogU⟩
  have hdL : rat 4384495129 62500000000 < deltaSquare12 4 1 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogL ⊢
    linarith
  have hdU : deltaSquare12 4 1 < rat 14030384413 200000000000 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogU ⊢
    linarith
  rcases q12_exp_enclosure (deltaSquare12 4 1)
      (rat 4384495129 62500000000) (rat 14030384413 200000000000)
      (rat 134083891411 125000000000) (rat 107267113129 100000000000)
      (by norm_num [rat]) (by norm_num [rat]) (by norm_num [rat]) hdL hdU
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial]) with ⟨heL, heU⟩
  unfold pSquare12 vSquare12
  exact q12_probability_enclosure (vB12 4 1) (deltaSquare12 4 1)
    (rat 134083891411 125000000000) (rat 107267113129 100000000000)
    (rat 15166421729 100000000000) (rat 1516642173 10000000000)
    (by norm_num [vB12]) (by norm_num [rat]) heL heU
    (by norm_num [vB12, rat]) (by norm_num [vB12, rat])

/-- Certified nearest rounding of this analytic model to eight decimal places. -/
theorem q1_d4_rounds8 : roundsTo8Real (pSquare12 4 1) 15166422 := by
  rcases q1_d4_enclosure with ⟨hL, hU⟩
  unfold roundsTo8Real
  constructor
  · exact (by norm_num [rat] :
      ((15166422 : ℝ) / 100000000 - 1 / 200000000) < rat 15166421729 100000000000).trans hL
  · exact hU.trans (by norm_num [rat] :
      rat 1516642173 10000000000 < ((15166422 : ℝ) / 100000000 + 1 / 200000000))

end
end PCD
