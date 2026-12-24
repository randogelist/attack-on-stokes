import PCD.Q12BaseBounds

namespace PCD

noncomputable section

/-- Exact rational enclosure of the q=2 square-loop model at d=3.
The proof uses only log(2) bounds, finite Taylor sums, and rational arithmetic. -/
theorem q2_d3_enclosure :
    rat 883963927 2500000000 < pSquare12 3 2 ∧
    pSquare12 3 2 < rat 35358557081 100000000000 := by
  rcases log_two_bounds with ⟨hlogL, hlogU⟩
  have hdL : rat 449159373 5000000000 < deltaSquare12 3 2 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogL ⊢
    linarith
  have hdU : deltaSquare12 3 2 < rat 89831874601 1000000000000 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogU ⊢
    linarith
  rcases q12_exp_enclosure (deltaSquare12 3 2)
      (rat 449159373 5000000000) (rat 89831874601 1000000000000)
      (rat 1093990340679 1000000000000) (rat 1093990340681 1000000000000)
      (by norm_num [rat]) (by norm_num [rat]) (by norm_num [rat]) hdL hdU
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial]) with ⟨heL, heU⟩
  unfold pSquare12 vSquare12
  exact q12_probability_enclosure (vB12 3 2) (deltaSquare12 3 2)
    (rat 1093990340679 1000000000000) (rat 1093990340681 1000000000000)
    (rat 883963927 2500000000) (rat 35358557081 100000000000)
    (by norm_num [vB12]) (by norm_num [rat]) heL heU
    (by norm_num [vB12, rat]) (by norm_num [vB12, rat])

/-- Certified nearest rounding of this analytic model to eight decimal places. -/
theorem q2_d3_rounds8 : roundsTo8Real (pSquare12 3 2) 35358557 := by
  rcases q2_d3_enclosure with ⟨hL, hU⟩
  unfold roundsTo8Real
  constructor
  · exact (by norm_num [rat] :
      ((35358557 : ℝ) / 100000000 - 1 / 200000000) < rat 883963927 2500000000).trans hL
  · exact hU.trans (by norm_num [rat] :
      rat 35358557081 100000000000 < ((35358557 : ℝ) / 100000000 + 1 / 200000000))

end
end PCD
