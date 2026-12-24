import PCD.Q12BaseBounds

namespace PCD

noncomputable section

/-- Exact rational enclosure of the q=2 square-loop model at d=7.
The proof uses only log(2) bounds, finite Taylor sums, and rational arithmetic. -/
theorem q2_d7_enclosure :
    rat 1794759897 12500000000 < pSquare12 7 2 ∧
    pSquare12 7 2 < rat 14358079177 100000000000 := by
  rcases log_two_bounds with ⟨hlogL, hlogU⟩
  have hdL : rat 589736931 100000000000 < deltaSquare12 7 2 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogL ⊢
    linarith
  have hdU : deltaSquare12 7 2 < rat 5897369311 1000000000000 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogU ⊢
    linarith
  rcases q12_exp_enclosure (deltaSquare12 7 2)
      (rat 589736931 100000000000) (rat 5897369311 1000000000000)
      (rat 502957396513 500000000000) (rat 251478698257 250000000000)
      (by norm_num [rat]) (by norm_num [rat]) (by norm_num [rat]) hdL hdU
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial]) with ⟨heL, heU⟩
  unfold pSquare12 vSquare12
  exact q12_probability_enclosure (vB12 7 2) (deltaSquare12 7 2)
    (rat 502957396513 500000000000) (rat 251478698257 250000000000)
    (rat 1794759897 12500000000) (rat 14358079177 100000000000)
    (by norm_num [vB12]) (by norm_num [rat]) heL heU
    (by norm_num [vB12, rat]) (by norm_num [vB12, rat])

/-- Certified nearest rounding of this analytic model to eight decimal places. -/
theorem q2_d7_rounds8 : roundsTo8Real (pSquare12 7 2) 14358079 := by
  rcases q2_d7_enclosure with ⟨hL, hU⟩
  unfold roundsTo8Real
  constructor
  · exact (by norm_num [rat] :
      ((14358079 : ℝ) / 100000000 - 1 / 200000000) < rat 1794759897 12500000000).trans hL
  · exact hU.trans (by norm_num [rat] :
      rat 14358079177 100000000000 < ((14358079 : ℝ) / 100000000 + 1 / 200000000))

end
end PCD
