import Spine.PAP687.CharacterPacket
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
PAP-687 prelean: native Dirichlet orthogonality adapter.

The conjugation/inversion step is taken directly from the native
MulChar.star_apply' and inv_apply_eq_inv' lemmas, as in the
existing character-Parseval donor.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Character values on the unit group modulo d. -/
def nativeDirichletEval (d : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (u : (ZMod d)ˣ) : ℂ :=
  χ (u : ZMod d)

/-- Native orthogonality on unit arguments in the conjugated packet convention. -/
theorem nativeDirichlet_orthogonality
    (d : ℕ) [NeZero d]
    (u v : (ZMod d)ˣ) :
    (∑ χ : DirichletCharacter ℂ d,
      star (nativeDirichletEval d χ u) *
        nativeDirichletEval d χ v) =
      if u = v then (d.totient : ℂ) else 0 := by
  rw [MulChar.star_apply' (χ) (u : ZMod d), MulChar.inv_apply_eq_inv']
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  by_cases h : u = v
  · subst v
    simp
  · have huv : (u : ZMod d) ≠ (v : ZMod d) := by
      intro he
      exact h (Units.ext he)
    simp [h, huv]

end Erdos687Jacobs.Spine.PAP687
