import CollatzDeltaOne.PotentialImprovement.Evaluator.Blocks

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

def reducedStart : ℕ := 21250
def reducedCount : ℕ := 44750

def reducedCertificate : ℕ :=
  blockSum reducedStart reducedCount + terminalSum

theorem reducedGrid : reducedStart + reducedCount = 66000 := by decide

theorem reducedFirstPoint : 570000 + 5*reducedStart = 676250 := by decide

theorem reducedLastPoint :
    570000 + 5*(reducedStart+reducedCount) = 900000 := by decide

theorem omitNonnegative {ι : Type*} (S T : Finset ι)
    (hST : S ⊆ T) (f : ι → ℕ) :
    (∑ i ∈ S, f i) ≤ ∑ i ∈ T, f i := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hST (by intros; omega)

end CollatzDeltaOne.PotentialImprovement.Evaluator
