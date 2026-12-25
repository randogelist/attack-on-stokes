import Mathlib

/-!
PAP-687 prelean: additive-character Gram interface.

The orthogonality and Parseval laws are explicit fields. The
module provides a receiver for the native additive-character
orthogonality theorem without asserting an unchecked proof.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {R H : Type*}
variable [Fintype R] [Fintype H]

/-- Additive character evaluation on a finite residue group. -/
structure FiniteAdditiveCharacterSystem where
  eval : H → R → ℂ
  orthogonality : ∀ a b : R,
    (∑ h : H, star (eval h a) * eval h b) =
      if a = b then (Fintype.card R : ℂ) else 0
  parseval : ∀ u : R → ℂ,
    (∑ h : H, ‖(∑ r : R, u r * eval h r)‖ ^ 2) =
      (Fintype.card R : ℝ) * ∑ r : R, ‖u r‖ ^ 2

/-- Additive-character packet over a finite residue coefficient. -/
def additivePacket
    (A : FiniteAdditiveCharacterSystem (R := R) (H := H))
    (u : R → ℂ) (h : H) : ℂ :=
  ∑ r : R, u r * A.eval h r

/-- Exact additive Parseval receiver. -/
theorem additivePacket_parseval
    (A : FiniteAdditiveCharacterSystem (R := R) (H := H))
    (u : R → ℂ) :
    (∑ h : H, ‖additivePacket A u h‖ ^ 2) =
      (Fintype.card R : ℝ) * ∑ r : R, ‖u r‖ ^ 2 := by
  simpa [additivePacket] using A.parseval u

end Erdos687Jacobs.Spine.PAP687
