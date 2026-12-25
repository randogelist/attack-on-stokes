import Spine.PAP687.CharacterPacket
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
PAP-687 prelean: unit-group character packet adapter.

The finite orthogonality law is kept explicit in the adapter
structure. A subsequent native theorem adapter should discharge
it using DirichletCharacter.sum_char_inv_mul_char_eq with the
required coefficient-ring hypotheses.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Abstract character packet on the unit group modulo d. -/
structure UnitGroupPacket (d : ℕ) [NeZero d] where
  system :
    FiniteCharacterSystem
      (G := (ZMod d)ˣ)
      (X := DirichletCharacter ℂ d)
  cardinality :
    Fintype.card (ZMod d)ˣ = Fintype.card (DirichletCharacter ℂ d)

/-- The unit-group packet reconstructs every function once its
orthogonality field is supplied. -/
theorem unitGroupPacket_reconstruct
    (d : ℕ) [NeZero d]
    (P : UnitGroupPacket d)
    (f : (ZMod d)ˣ → ℂ) (u : (ZMod d)ˣ) :
    (∑ χ : DirichletCharacter ℂ d,
      packetCoefficient P.system f χ * P.system.eval χ u) = f u :=
  packet_fourier_inversion P.system f u

end Erdos687Jacobs.Spine.PAP687
