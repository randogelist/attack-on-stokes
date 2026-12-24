import PCD.Q12BaseBounds

namespace PCD

noncomputable section

/-- Exact rational enclosure of the q=2 square-loop model at d=9.
The proof uses only log(2) bounds, finite Taylor sums, and rational arithmetic. -/
theorem q2_d9_enclosure :
    rat 11137695939 100000000000 < pSquare12 9 2 ∧
    pSquare12 9 2 < rat 556884797 5000000000 := by
  rcases log_two_bounds with ⟨hlogL, hlogU⟩
  have hdL : rat 2688900833 1000000000000 < deltaSquare12 9 2 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogL ⊢
    linarith
  have hdU : deltaSquare12 9 2 < rat 1344450417 500000000000 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogU ⊢
    linarith
  rcases q12_exp_enclosure (deltaSquare12 9 2)
      (rat 2688900833 1000000000000) (rat 1344450417 500000000000)
      (rat 1002692519169 1000000000000) (rat 1002692519171 1000000000000)
      (by norm_num [rat]) (by norm_num [rat]) (by norm_num [rat]) hdL hdU
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial]) with ⟨heL, heU⟩
  unfold pSquare12 vSquare12
  exact q12_probability_enclosure (vB12 9 2) (deltaSquare12 9 2)
    (rat 1002692519169 1000000000000) (rat 1002692519171 1000000000000)
    (rat 11137695939 100000000000) (rat 556884797 5000000000)
    (by norm_num [vB12]) (by norm_num [rat]) heL heU
    (by norm_num [vB12, rat]) (by norm_num [vB12, rat])

/-- Certified nearest rounding of this analytic model to eight decimal places. -/
theorem q2_d9_rounds8 : roundsTo8Real (pSquare12 9 2) 11137696 := by
  rcases q2_d9_enclosure with ⟨hL, hU⟩
  unfold roundsTo8Real
  constructor
  · exact (by norm_num [rat] :
      ((11137696 : ℝ) / 100000000 - 1 / 200000000) < rat 11137695939 100000000000).trans hL
  · exact hU.trans (by norm_num [rat] :
      rat 556884797 5000000000 < ((11137696 : ℝ) / 100000000 + 1 / 200000000))

end
end PCD
