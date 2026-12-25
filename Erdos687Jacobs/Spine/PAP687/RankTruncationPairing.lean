import Spine.PAP687.RankTruncation
import Spine.PAP687.FiniteRank

/-!
PAP-687 prelean: exact bilinear pairing decomposition induced
by finite-rank truncation.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {A B ι : Type*}
variable [Fintype A] [Fintype B] [Fintype ι]

/-- The rank-truncated kernel and its exact remainder form a
KernelDecomposition for the generic bilinear receiver. -/
def rankTruncationDecomposition
    (W : A → B → ℂ)
    (J : Finset ι) (left : ι → A → ℂ) (right : ι → B → ℂ) :
    KernelDecomposition W where
  rank := J.card
  left := fun j a => left (J.orderEmbOfFin rfl j) a
  right := fun j b => right (J.orderEmbOfFin rfl j) b
  error := truncationError W J left right
  exact_decomposition := by
    intro a b
    -- The finite rank index is reindexed by the embedding of J.
    sorry

end Erdos687Jacobs.Spine.PAP687
