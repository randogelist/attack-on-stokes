import Spine.PAP687.PacketEnergy
import Spine.PAP687.PacketL2Budget

/-!
PAP-687 prelean: convert an attached Parseval packet system
into the coefficient L2 bound consumed by the bilinear receiver.
The Parseval law remains explicit in the system structure.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {G X : Type*}
variable [Fintype G] [Fintype X] [DecidableEq G] [DecidableEq X]

/-- The coefficient function associated with the Parseval system. -/
def parsevalPacket
    (S : ParsevalFiniteCharacterSystem (G := G) (X := X))
    (f : G → ℂ) : X → ℂ :=
  fun χ => packetEnergyCoefficient S.eval f χ

/-- Parseval gives an explicit L2 bound for the packet coefficients. -/
theorem parsevalPacket_l2Bound
    (S : ParsevalFiniteCharacterSystem (G := G) (X := X))
    (f : G → ℂ) :
    packetL2Squared (parsevalPacket S f) =
      (∑ u : G, ‖f u‖ ^ 2) / (Fintype.card G : ℝ) := by
  unfold packetL2Squared parsevalPacket
  exact packetEnergy_parseval S f

/-- Construct the generic packet L2 receiver from Parseval. -/
def parsevalPacketBound
    (S : ParsevalFiniteCharacterSystem (G := G) (X := X))
    (f : G → ℂ) :
    PacketL2Bound (parsevalPacket S f) where
  bound := (∑ u : G, ‖f u‖ ^ 2) / (Fintype.card G : ℝ)
  bound_nonneg := by
    apply div_nonneg
    · exact Finset.sum_nonneg fun u hu => sq_nonneg ‖f u‖
    · exact_mod_cast Nat.cast_nonneg _
  estimate := by
    rw [parsevalPacket_l2Bound]

end Erdos687Jacobs.Spine.PAP687
