import Spine.PAP687.CharacterPacket

/-!
PAP-687 downstream prelean: inverse-residue phase as a finite
character packet on a finite unit group.

The finite orthogonal character system is supplied explicitly.
This isolates the exact Fourier transform from the arithmetic
proof that native Dirichlet characters instantiate the system.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {G X : Type*}
variable [Fintype G] [Fintype X] [DecidableEq G]

/-- Inverse-residue phase attached to a chosen center b. -/
def inverseResiduePhase
    (phase : G → ℂ) (b : G) : G → ℂ :=
  fun u => phase (u⁻¹ * b)

/-- Character packet coefficients of the inverse-residue phase. -/
def inverseResidueCoefficient
    (S : FiniteCharacterSystem (G := G) (X := X))
    (phase : G → ℂ) (b : G) (χ : X) : ℂ :=
  packetCoefficient S (inverseResiduePhase phase b) χ

/-- Exact reconstruction of the inverse-residue phase from its
finite character packet. -/
theorem inverseResiduePacket_reconstruct
    (S : FiniteCharacterSystem (G := G) (X := X))
    (phase : G → ℂ) (b u : G) :
    (∑ χ : X, inverseResidueCoefficient S phase b χ * S.eval χ u) =
      phase (u⁻¹ * b) := by
  simpa [inverseResidueCoefficient, inverseResiduePhase] using
    packet_fourier_inversion S (inverseResiduePhase phase b) u

/-- The coefficient norm is the exact finite transform output;
its quantitative estimate is supplied by the packet energy module. -/
def inverseResiduePacketEnergy
    (S : FiniteCharacterSystem (G := G) (X := X))
    (phase : G → ℂ) (b : G) : ℝ :=
  ∑ χ : X, ‖inverseResidueCoefficient S phase b χ‖ ^ 2

end Erdos687Jacobs.Spine.PAP687
