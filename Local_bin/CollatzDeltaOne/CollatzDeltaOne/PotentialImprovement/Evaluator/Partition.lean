import CollatzDeltaOne.PotentialImprovement.Evaluator.Blocks

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem gridPartition (j : ℕ) (hj : j < 66000) :
    j / 1000 < 66 ∧ j % 1000 < 1000 ∧
      1000 * (j / 1000) + j % 1000 = j := by
  omega

theorem gridIndex (b i : ℕ) (hb : b < 66) (hi : i < 1000) :
    1000*b+i < 66000 ∧
      (1000*b+i)/1000 = b ∧ (1000*b+i)%1000 = i := by
  omega

theorem blockGridInjective (b i c j : ℕ)
    (hi : i < 1000) (hj : j < 1000)
    (h : 1000*b+i = 1000*c+j) :
    b = c ∧ i = j := by omega

theorem gridEndpoints (b i : ℕ) :
    570005 + 5*(1000*b+i) =
      570000 + 5*(1000*b+i+1) := by omega

end CollatzDeltaOne.PotentialImprovement.Evaluator
