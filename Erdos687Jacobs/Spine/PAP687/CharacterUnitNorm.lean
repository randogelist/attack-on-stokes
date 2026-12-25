import Mathlib

/-!
PAP-687 prelean: conjugation/inversion compatibility for
unitary complex characters.

The unit-modulus character property is kept as an explicit
structure field. This avoids treating an arbitrary homomorphism
into nonzero complex numbers as unitary.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {G : Type*} [Group G]

/-- A complex-valued group character with unit-modulus values. -/
structure UnitaryComplexCharacter where
  eval : G →* ℂˣ
  unitModulus : ∀ g, ‖(eval g : ℂ)‖ = 1

/-- For a unit-modulus complex character, conjugation equals inversion. -/
theorem unitaryCharacter_star
    (χ : UnitaryComplexCharacter G) (g : G) :
    star (χ.eval g : ℂ) = (χ.eval g : ℂ)⁻¹ := by
  apply (Complex.norm_eq_one_iff.mp (χ.unitModulus g)).2

/-- The inverse character value is the value at the group inverse. -/
theorem unitaryCharacter_star_eq_inverse
    (χ : UnitaryComplexCharacter G) (g : G) :
    star (χ.eval g : ℂ) = (χ.eval g⁻¹ : ℂ) := by
  rw [unitaryCharacter_star]
  simp

end Erdos687Jacobs.Spine.PAP687
