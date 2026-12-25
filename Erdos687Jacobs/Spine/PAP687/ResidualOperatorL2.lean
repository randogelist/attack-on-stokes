import Spine.PAP687.AdjointGram
import Spine.PAP687.PacketL2Budget

/-!
PAP-687 prelean: residual-kernel operator L2 bound.

The operator estimate is an explicit analytic attachment. This
module provides the interface that converts it to the bilinear
pairing budget used by the final margin receiver.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {A B : Type*}
variable [Fintype A] [Fintype B]

/-- L2 norm squared on a finite index type. -/
def finiteL2Squared (f : A → ℂ) : ℝ :=
  ∑ a : A, ‖f a‖ ^ 2

/-- Operator norm certificate for a finite kernel. -/
structure KernelL2OperatorBound (E : A → B → ℂ) where
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  estimate : ∀ u v,
    ‖bilinearPairing E u v‖ ≤
      constant * Real.sqrt (finiteL2Squared u) *
        Real.sqrt (∑ b : B, ‖v b‖ ^ 2)

/-- The supplied kernel operator estimate gives the exact
residual contribution needed by the PAP budget. -/
theorem residualKernel_pairing_bound
    (E : A → B → ℂ) (u : A → ℂ) (v : B → ℂ)
    (H : KernelL2OperatorBound E) :
    ‖bilinearPairing E u v‖ ≤
      H.constant * Real.sqrt (finiteL2Squared u) *
        Real.sqrt (∑ b : B, ‖v b‖ ^ 2) :=
  H.estimate u v

end Erdos687Jacobs.Spine.PAP687
