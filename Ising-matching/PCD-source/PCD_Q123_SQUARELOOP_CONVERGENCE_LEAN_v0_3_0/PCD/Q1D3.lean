import PCD.Q12BaseBounds

namespace PCD

noncomputable section

/-- Exact rational enclosure of the q=1 square-loop model at d=3.
The proof uses only log(2) bounds, finite Taylor sums, and rational arithmetic. -/
theorem q1_d3_enclosure :
    rat 2878722103 12500000000 < pSquare12 3 1 ∧
    pSquare12 3 1 < rat 921191073 4000000000 := by
  rcases log_two_bounds with ⟨hlogL, hlogU⟩
  have hdL : rat 179663749201 1000000000000 < deltaSquare12 3 1 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogL ⊢
    linarith
  have hdU : deltaSquare12 3 1 < rat 89831874601 500000000000 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogU ⊢
    linarith
  rcases q12_exp_enclosure (deltaSquare12 3 1)
      (rat 179663749201 1000000000000) (rat 89831874601 500000000000)
      (rat 2393629731 2000000000) (rat 598407432751 500000000000)
      (by norm_num [rat]) (by norm_num [rat]) (by norm_num [rat]) hdL hdU
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial]) with ⟨heL, heU⟩
  unfold pSquare12 vSquare12
  exact q12_probability_enclosure (vB12 3 1) (deltaSquare12 3 1)
    (rat 2393629731 2000000000) (rat 598407432751 500000000000)
    (rat 2878722103 12500000000) (rat 921191073 4000000000)
    (by norm_num [vB12]) (by norm_num [rat]) heL heU
    (by norm_num [vB12, rat]) (by norm_num [vB12, rat])

/-- Certified nearest rounding of this analytic model to eight decimal places. -/
theorem q1_d3_rounds8 : roundsTo8Real (pSquare12 3 1) 23029777 := by
  rcases q1_d3_enclosure with ⟨hL, hU⟩
  unfold roundsTo8Real
  constructor
  · exact (by norm_num [rat] :
      ((23029777 : ℝ) / 100000000 - 1 / 200000000) < rat 2878722103 12500000000).trans hL
  · exact hU.trans (by norm_num [rat] :
      rat 921191073 4000000000 < ((23029777 : ℝ) / 100000000 + 1 / 200000000))

end
end PCD
