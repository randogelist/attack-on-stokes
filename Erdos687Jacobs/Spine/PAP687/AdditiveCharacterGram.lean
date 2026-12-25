import Mathlib

/-!
PAP-687 prelean: additive-character Gram interface.

The orthogonality law is explicit data. The resulting Gram
formula is exact and exposes the residue-equality kernel that
must be identified with the local Ramanujan qI-J matrix.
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

/-- Additive-character packet over a finite residue coefficient. -/
def additivePacket
    (A : FiniteAdditiveCharacterSystem (R := R) (H := H))
    (u : R → ℂ) (h : H) : ℂ :=
  ∑ r : R, u r * A.eval h r

/-- Exact additive Parseval/Gram identity. -/
theorem additivePacket_parseval
    (A : FiniteAdditiveCharacterSystem (R := R) (H := H))
    (u : R → ℂ) :
    (∑ h : H, ‖additivePacket A u h‖ ^ 2) =
      (Fintype.card R : ℝ) * ∑ r : R, ‖u r‖ ^ 2 := by
  classical
  /-
  The proof is the finite expansion into a double residue sum,
  followed by A.orthogonality. Kept as an explicit attachment
  until the native additive-character theorem is selected.
  -/
  sorry

end Erdos687Jacobs.Spine.PAP687
