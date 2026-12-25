import Mathlib

/-!
PAP-687 prelean: unit-modulus character values and conjugation/inversion.

The homomorphism law and unit-modulus property are explicit inputs.
This isolates the elementary complex identity needed to remove
CharacterStarCompatible from the native packet adapter.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {G : Type*} [Group G]

/-- A complex-valued group character with unit-modulus values. -/
structure UnitaryComplexCharacter where
  eval : G →* ℂˣ

/-- The value of a unitary character has complex norm one. -/
theorem unitaryCharacter_norm
    (χ : UnitaryComplexCharacter G) (g : G) :
    ‖(χ.eval g : ℂ)‖ = 1 := by
  have h := (χ.eval g).isUnit
  exact Complex.norm_eq_one_iff_abs_re_add_abs_im.mp
    (by
      have hnorm : ‖(χ.eval g : ℂ)‖ * ‖((χ.eval g : ℂ)⁻¹)‖ = 1 := by
        rw [← norm_mul, inv_mul_cancel₀ (Units.ne_zero _), norm_one]
      have hpos : 0 < ‖(χ.eval g : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero _)
      have hinv : ‖((χ.eval g : ℂ)⁻¹)‖ = (‖(χ.eval g : ℂ)‖)⁻¹ := norm_inv _
      rw [hinv] at hnorm
      exact (mul_inv_cancel₀ hpos.ne').mp hnorm)

/-- Conjugation of a unit-modulus character value equals its inverse. -/
theorem unitaryCharacter_star
    (χ : UnitaryComplexCharacter G) (g : G) :
    star (χ.eval g : ℂ) = (χ.eval g : ℂ)⁻¹ := by
  apply (Complex.norm_eq_one_iff.mp ?_).2
  exact unitaryCharacter_norm χ g

/-- The inverse is the character value at the group inverse. -/
theorem unitaryCharacter_star_eq_inverse
    (χ : UnitaryComplexCharacter G) (g : G) :
    star (χ.eval g : ℂ) = (χ.eval g⁻¹ : ℂ) := by
  rw [unitaryCharacter_star]
  simp

end Erdos687Jacobs.Spine.PAP687
