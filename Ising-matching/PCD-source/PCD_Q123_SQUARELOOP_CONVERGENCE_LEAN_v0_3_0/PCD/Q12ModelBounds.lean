import PCD.Q12BaseBounds

namespace PCD

noncomputable section

/-- The q=1,2 seed is positive and below one on the certified dimension grid. -/
theorem q12_vB_bounds (d q : Nat) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    0 < vB12 d q ∧ vB12 d q < 1 := by
  interval_cases d <;> interval_cases q <;> norm_num [vB12]

/-- Every q=1,2 square-loop exponent belongs to the Taylor enclosure domain. -/
theorem q12_deltaSquare_bounds (d q : Nat) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    0 ≤ deltaSquare12 d q ∧ deltaSquare12 d q ≤ 1 := by
  rcases log_two_bounds with ⟨hlogL, hlogU⟩
  norm_num [rat] at hlogL hlogU
  have hlog0 : (0 : ℝ) ≤ Real.log 2 := by linarith
  have hlog1 : Real.log 2 ≤ (1 : ℝ) := by linarith
  interval_cases d <;> interval_cases q <;> constructor <;>
    norm_num [deltaSquare12, deltaPlanar12, tRatio12] <;> linarith

/-- Uniform input domain for the q=1,2 model enclosure and convergence proofs. -/
theorem q12_model_bounds (d q : Nat) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    0 < vB12 d q ∧ vB12 d q < 1 ∧
      0 ≤ deltaSquare12 d q ∧ deltaSquare12 d q ≤ 1 := by
  rcases q12_vB_bounds d q hd3 hd11 hq1 hq2 with ⟨hvL, hvU⟩
  rcases q12_deltaSquare_bounds d q hd3 hd11 hq1 hq2 with ⟨hdL, hdU⟩
  exact ⟨hvL, hvU, hdL, hdU⟩

end
end PCD
