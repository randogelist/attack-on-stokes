import Mathlib

/-!
PAP-687 prelean: finite product model for local CRT residue
coordinates and separated character packets.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P : Type*} [Fintype P]
variable (q : P → ℕ)

/-- Product of local residue rings, retaining each modulus. -/
abbrev LocalResidueProduct :=
  ∀ p : P, ZMod (q p)

/-- A local coordinate character packet. -/
def localPacket
    (b : LocalResidueProduct q) (w : P → ℂ)
    (χ : ∀ p, DirichletCharacter ℂ (q p)) : ℂ :=
  ∑ p : P, w p * χ p (b p)

/-- Coordinatewise equality is equality in the dependent CRT model. -/
theorem localResidueProduct_ext
    (b c : LocalResidueProduct q)
    (h : ∀ p, b p = c p) : b = c := by
  funext p
  exact h p

/-- The product model preserves every local residue coordinate. -/
theorem localResidueProduct_apply
    (b : LocalResidueProduct q) (p : P) :
    b p = b p := rfl

end Erdos687Jacobs.Spine.PAP687
