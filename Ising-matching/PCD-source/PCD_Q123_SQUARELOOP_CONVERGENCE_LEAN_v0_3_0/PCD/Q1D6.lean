import PCD.Q12BaseBounds

namespace PCD

noncomputable section

/-- Exact rational enclosure of the q=1 square-loop model at d=6.
The proof uses only log(2) bounds, finite Taylor sums, and rational arithmetic. -/
theorem q1_d6_enclosure :
    rat 9250618659 100000000000 < pSquare12 6 1 ∧
    pSquare12 6 1 < rat 462530933 5000000000 := by
  rcases log_two_bounds with ⟨hlogL, hlogU⟩
  have hdL : rat 958693423 50000000000 < deltaSquare12 6 1 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogL ⊢
    linarith
  have hdU : deltaSquare12 6 1 < rat 19173868461 1000000000000 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogU ⊢
    linarith
  rcases q12_exp_enclosure (deltaSquare12 6 1)
      (rat 958693423 50000000000) (rat 19173868461 1000000000000)
      (rat 1019358867567 1000000000000) (rat 1019358867569 1000000000000)
      (by norm_num [rat]) (by norm_num [rat]) (by norm_num [rat]) hdL hdU
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial]) with ⟨heL, heU⟩
  unfold pSquare12 vSquare12
  exact q12_probability_enclosure (vB12 6 1) (deltaSquare12 6 1)
    (rat 1019358867567 1000000000000) (rat 1019358867569 1000000000000)
    (rat 9250618659 100000000000) (rat 462530933 5000000000)
    (by norm_num [vB12]) (by norm_num [rat]) heL heU
    (by norm_num [vB12, rat]) (by norm_num [vB12, rat])

/-- Certified nearest rounding of this analytic model to eight decimal places. -/
theorem q1_d6_rounds8 : roundsTo8Real (pSquare12 6 1) 9250619 := by
  rcases q1_d6_enclosure with ⟨hL, hU⟩
  unfold roundsTo8Real
  constructor
  · exact (by norm_num [rat] :
      ((9250619 : ℝ) / 100000000 - 1 / 200000000) < rat 9250618659 100000000000).trans hL
  · exact hU.trans (by norm_num [rat] :
      rat 462530933 5000000000 < ((9250619 : ℝ) / 100000000 + 1 / 200000000))

end
end PCD
