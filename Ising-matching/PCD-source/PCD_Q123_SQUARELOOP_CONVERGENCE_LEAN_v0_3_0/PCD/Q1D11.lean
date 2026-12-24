import PCD.Q12BaseBounds

namespace PCD

noncomputable section

/-- Exact rational enclosure of the q=1 square-loop model at d=11.
The proof uses only log(2) bounds, finite Taylor sums, and rational arithmetic. -/
theorem q1_d11_enclosure :
    rat 4775014437 100000000000 < pSquare12 11 1 ∧
    pSquare12 11 1 < rat 2387507219 50000000000 := by
  rcases log_two_bounds with ⟨hlogL, hlogU⟩
  have hdL : rat 2886910373 1000000000000 < deltaSquare12 11 1 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogL ⊢
    linarith
  have hdU : deltaSquare12 11 1 < rat 1443455187 500000000000 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogU ⊢
    linarith
  rcases q12_exp_enclosure (deltaSquare12 11 1)
      (rat 2886910373 1000000000000) (rat 1443455187 500000000000)
      (rat 1002891081511 1000000000000) (rat 1002891081513 1000000000000)
      (by norm_num [rat]) (by norm_num [rat]) (by norm_num [rat]) hdL hdU
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial]) with ⟨heL, heU⟩
  unfold pSquare12 vSquare12
  exact q12_probability_enclosure (vB12 11 1) (deltaSquare12 11 1)
    (rat 1002891081511 1000000000000) (rat 1002891081513 1000000000000)
    (rat 4775014437 100000000000) (rat 2387507219 50000000000)
    (by norm_num [vB12]) (by norm_num [rat]) heL heU
    (by norm_num [vB12, rat]) (by norm_num [vB12, rat])

/-- Certified nearest rounding of this analytic model to eight decimal places. -/
theorem q1_d11_rounds8 : roundsTo8Real (pSquare12 11 1) 4775014 := by
  rcases q1_d11_enclosure with ⟨hL, hU⟩
  unfold roundsTo8Real
  constructor
  · exact (by norm_num [rat] :
      ((4775014 : ℝ) / 100000000 - 1 / 200000000) < rat 4775014437 100000000000).trans hL
  · exact hU.trans (by norm_num [rat] :
      rat 2387507219 50000000000 < ((4775014 : ℝ) / 100000000 + 1 / 200000000))

end
end PCD
