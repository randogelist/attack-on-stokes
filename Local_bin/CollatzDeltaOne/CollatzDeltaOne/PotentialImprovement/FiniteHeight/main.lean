import CollatzDeltaOne.PotentialImprovement.Spine.Directed

namespace CollatzDeltaOne.PotentialImprovement.FiniteHeight

def candidate : ℕ := 363106041253456299101734338

theorem candidateGain : 363106041247661670699308642 < candidate := by
  norm_num [candidate]

theorem candidateTransfer (I : ℝ)
    (h : (candidate : ℝ) / 10^24 ≤ I) :
    (363106041247661670699308642 : ℝ) / 10^24 < I := by
  apply lt_of_lt_of_le _ h
  norm_num [candidate]

end CollatzDeltaOne.PotentialImprovement.FiniteHeight
