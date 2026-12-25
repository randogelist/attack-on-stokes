import Spine.PAP687.PacketEnergy

/-!
PAP-687 prelean: coefficient-aware L2 packet budget.

The large-sieve/Gram estimate is an explicit hypothesis. This
module records how it combines with an operator norm without
replacing the L2 coefficient norm by an L1 sum.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {X : Type*} [Fintype X]

/-- L2 norm squared of a finite coefficient packet. -/
def packetL2Squared (c : X → ℂ) : ℝ :=
  ∑ x : X, ‖c x‖ ^ 2

/-- A coefficient-aware packet estimate supplied by Parseval,
a Gram theorem, or a multiplicative large sieve. -/
structure PacketL2Bound (c : X → ℂ) where
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  estimate : packetL2Squared c ≤ bound

/-- A linear operator estimate on the packet coefficient vector. -/
structure PacketOperatorBound (c : X → ℂ) where
  operatorNorm : ℝ
  operatorNorm_nonneg : 0 ≤ operatorNorm
  estimate : ∀ (T : X → ℂ),
    ‖∑ x : X, c x * T x‖ ≤
      operatorNorm * Real.sqrt (packetL2Squared c)

theorem packet_pairing_bound
    (c : X → ℂ) (T : X → ℂ)
    (B : PacketL2Bound c) (O : PacketOperatorBound c) :
    ‖∑ x : X, c x * T x‖ ≤
      O.operatorNorm * Real.sqrt B.bound := by
  calc
    _ ≤ O.operatorNorm * Real.sqrt (packetL2Squared c) :=
      O.estimate T
    _ ≤ O.operatorNorm * Real.sqrt B.bound := by
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt B.estimate) O.operatorNorm_nonneg

end Erdos687Jacobs.Spine.PAP687
