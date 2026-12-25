import Spine.PAP687.RankTruncation
import Spine.PAP687.FiniteRank

/-!
PAP-687 prelean: bilinear receiver for a finite-rank truncation
certificate. The exact kernel decomposition remains explicit
data until the index-reindexing adapter is supplied.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {A B : Type*}
variable [Fintype A] [Fintype B]

/-- Exact rank-plus-error decomposition certificate. -/
structure RankTruncationPairingCertificate
    (W : A → B → ℂ) where
  decomposition : KernelDecomposition W

/-- The generic finite-rank pairing identity applies to a
rank-truncation certificate. -/
theorem rankTruncation_pairing_decomposition
    (W : A → B → ℂ) (u : A → ℂ) (v : B → ℂ)
    (C : RankTruncationPairingCertificate W) :
    bilinearPairing W u v =
      (∑ j : Fin C.decomposition.rank,
        (∑ a : A, u a * C.decomposition.left j a) *
        (∑ b : B, C.decomposition.right j b * v b))
      + bilinearPairing C.decomposition.error u v :=
  bilinearPairing_decomposition W u v C.decomposition

end Erdos687Jacobs.Spine.PAP687
