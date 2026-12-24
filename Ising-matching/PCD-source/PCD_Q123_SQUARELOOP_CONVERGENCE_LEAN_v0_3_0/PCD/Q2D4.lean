import PCD.Q12BaseBounds

namespace PCD

noncomputable section

/-- Exact rational enclosure of the q=2 square-loop model at d=4.
The proof uses only log(2) bounds, finite Taylor sums, and rational arithmetic. -/
theorem q2_d4_enclosure :
    rat 400990997 1562500000 < pSquare12 4 2 ∧
    pSquare12 4 2 < rat 25663423809 100000000000 := by
  rcases log_two_bounds with ⟨hlogL, hlogU⟩
  have hdL : rat 4384495129 125000000000 < deltaSquare12 4 2 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogL ⊢
    linarith
  have hdU : deltaSquare12 4 2 < rat 35075961033 1000000000000 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogU ⊢
    linarith
  rcases q12_exp_enclosure (deltaSquare12 4 2)
      (rat 4384495129 125000000000) (rat 35075961033 1000000000000)
      (rat 1035698378529 1000000000000) (rat 1035698378531 1000000000000)
      (by norm_num [rat]) (by norm_num [rat]) (by norm_num [rat]) hdL hdU
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial]) with ⟨heL, heU⟩
  unfold pSquare12 vSquare12
  exact q12_probability_enclosure (vB12 4 2) (deltaSquare12 4 2)
    (rat 1035698378529 1000000000000) (rat 1035698378531 1000000000000)
    (rat 400990997 1562500000) (rat 25663423809 100000000000)
    (by norm_num [vB12]) (by norm_num [rat]) heL heU
    (by norm_num [vB12, rat]) (by norm_num [vB12, rat])

/-- Certified nearest rounding of this analytic model to eight decimal places. -/
theorem q2_d4_rounds8 : roundsTo8Real (pSquare12 4 2) 25663424 := by
  rcases q2_d4_enclosure with ⟨hL, hU⟩
  unfold roundsTo8Real
  constructor
  · exact (by norm_num [rat] :
      ((25663424 : ℝ) / 100000000 - 1 / 200000000) < rat 400990997 1562500000).trans hL
  · exact hU.trans (by norm_num [rat] :
      rat 25663423809 100000000000 < ((25663424 : ℝ) / 100000000 + 1 / 200000000))

end
end PCD
