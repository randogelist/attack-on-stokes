import PCD.Q12BaseBounds

namespace PCD

noncomputable section

/-- Exact rational enclosure of the q=1 square-loop model at d=5.
The proof uses only log(2) bounds, finite Taylor sums, and rational arithmetic. -/
theorem q1_d5_enclosure :
    rat 5726853579 50000000000 < pSquare12 5 1 ∧
    pSquare12 5 1 < rat 11453707159 100000000000 := by
  rcases log_two_bounds with ⟨hlogL, hlogU⟩
  have hdL : rat 17114745199 500000000000 < deltaSquare12 5 1 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogL ⊢
    linarith
  have hdU : deltaSquare12 5 1 < rat 34229490399 1000000000000 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogU ⊢
    linarith
  rcases q12_exp_enclosure (deltaSquare12 5 1)
      (rat 17114745199 500000000000) (rat 34229490399 1000000000000)
      (rat 517411030603 500000000000) (rat 1034822061209 1000000000000)
      (by norm_num [rat]) (by norm_num [rat]) (by norm_num [rat]) hdL hdU
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial]) with ⟨heL, heU⟩
  unfold pSquare12 vSquare12
  exact q12_probability_enclosure (vB12 5 1) (deltaSquare12 5 1)
    (rat 517411030603 500000000000) (rat 1034822061209 1000000000000)
    (rat 5726853579 50000000000) (rat 11453707159 100000000000)
    (by norm_num [vB12]) (by norm_num [rat]) heL heU
    (by norm_num [vB12, rat]) (by norm_num [vB12, rat])

/-- Certified nearest rounding of this analytic model to eight decimal places. -/
theorem q1_d5_rounds8 : roundsTo8Real (pSquare12 5 1) 11453707 := by
  rcases q1_d5_enclosure with ⟨hL, hU⟩
  unfold roundsTo8Real
  constructor
  · exact (by norm_num [rat] :
      ((11453707 : ℝ) / 100000000 - 1 / 200000000) < rat 5726853579 50000000000).trans hL
  · exact hU.trans (by norm_num [rat] :
      rat 11453707159 100000000000 < ((11453707 : ℝ) / 100000000 + 1 / 200000000))

end
end PCD
