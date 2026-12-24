import PCD.Q12BaseBounds

namespace PCD

noncomputable section

/-- Exact rational enclosure of the q=1 square-loop model at d=8.
The proof uses only log(2) bounds, finite Taylor sums, and rational arithmetic. -/
theorem q1_d8_enclosure :
    rat 419695883 6250000000 < pSquare12 8 1 ∧
    pSquare12 8 1 < rat 6715134129 100000000000 := by
  rcases log_two_bounds with ⟨hlogL, hlogU⟩
  have hdL : rat 3881624211 500000000000 < deltaSquare12 8 1 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogL ⊢
    linarith
  have hdU : deltaSquare12 8 1 < rat 7763248423 1000000000000 := by
    norm_num [deltaSquare12, deltaPlanar12, tRatio12, rat] at hlogU ⊢
    linarith
  rcases q12_exp_enclosure (deltaSquare12 8 1)
      (rat 3881624211 500000000000) (rat 7763248423 1000000000000)
      (rat 201558692113 200000000000) (rat 1007793460567 1000000000000)
      (by norm_num [rat]) (by norm_num [rat]) (by norm_num [rat]) hdL hdU
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [rat, Finset.sum_range_succ, Nat.factorial]) with ⟨heL, heU⟩
  unfold pSquare12 vSquare12
  exact q12_probability_enclosure (vB12 8 1) (deltaSquare12 8 1)
    (rat 201558692113 200000000000) (rat 1007793460567 1000000000000)
    (rat 419695883 6250000000) (rat 6715134129 100000000000)
    (by norm_num [vB12]) (by norm_num [rat]) heL heU
    (by norm_num [vB12, rat]) (by norm_num [vB12, rat])

/-- Certified nearest rounding of this analytic model to eight decimal places. -/
theorem q1_d8_rounds8 : roundsTo8Real (pSquare12 8 1) 6715134 := by
  rcases q1_d8_enclosure with ⟨hL, hU⟩
  unfold roundsTo8Real
  constructor
  · exact (by norm_num [rat] :
      ((6715134 : ℝ) / 100000000 - 1 / 200000000) < rat 419695883 6250000000).trans hL
  · exact hU.trans (by norm_num [rat] :
      rat 6715134129 100000000000 < ((6715134 : ℝ) / 100000000 + 1 / 200000000))

end
end PCD
