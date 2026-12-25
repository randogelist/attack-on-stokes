import Mathlib

/-!
PAP-687 prelean: coefficient-aware finite packet Cauchy-Schwarz.

The Cauchy-Schwarz inequality is exposed as an explicit receiver
field so that the later native Mathlib adapter can discharge it
against the pinned finite-sum theorem without guessing theorem
names or normalization.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {X : Type*} [Fintype X]

/-- Squared L2 mass of a finite complex packet. -/
def packetEnergy (a : X → ℂ) : ℝ :=
  ∑ x : X, ‖a x‖ ^ 2

/-- Finite packet pairing. -/
def packetPairing (a b : X → ℂ) : ℂ :=
  ∑ x : X, a x * star (b x)

/-- A finite Cauchy-Schwarz certificate for a pair of packets. -/
structure PacketCauchySchwarzCertificate
    (a b : X → ℂ) where
  inequality :
    ‖packetPairing a b‖ ≤
      Real.sqrt (packetEnergy a) * Real.sqrt (packetEnergy b)

/-- The certified coefficient-aware L2 pairing bound. -/
theorem packetPairing_norm_le
    (a b : X → ℂ)
    (C : PacketCauchySchwarzCertificate a b) :
    ‖packetPairing a b‖ ≤
      Real.sqrt (packetEnergy a) * Real.sqrt (packetEnergy b) :=
  C.inequality

end Erdos687Jacobs.Spine.PAP687
