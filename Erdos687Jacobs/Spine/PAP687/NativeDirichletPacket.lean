import Spine.PAP687.CharacterPacket
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
PAP-687 prelean: native Dirichlet orthogonality adapter.

The compatibility between complex conjugation and character
inversion is stated explicitly. The finite cardinality normalization
is also explicit, so the native orthogonality theorem is not
silently coerced into a different normalization.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Character values on the unit group modulo d. -/
def nativeDirichletEval (d : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (u : (ZMod d)ˣ) : ℂ :=
  χ (u : ZMod d)

/-- Complex conjugation agrees with inversion on the values of
the chosen Dirichlet characters on units. -/
def CharacterStarCompatible (d : ℕ) [NeZero d] : Prop :=
  ∀ χ : DirichletCharacter ℂ d, ∀ u : (ZMod d)ˣ,
    star (nativeDirichletEval d χ u) =
      nativeDirichletEval d χ u⁻¹

/-- Native orthogonality on unit arguments, rewritten in the
conjugated convention used by the finite packet module. -/
theorem nativeDirichlet_orthogonality
    (d : ℕ) [NeZero d]
    (hstar : CharacterStarCompatible d)
    (u v : (ZMod d)ˣ) :
    (∑ χ : DirichletCharacter ℂ d,
      star (nativeDirichletEval d χ u) *
        nativeDirichletEval d χ v) =
      if u = v then (d.totient : ℂ) else 0 := by
  classical
  have h :=
    DirichletCharacter.sum_char_inv_mul_char_eq
      (R := ℂ) (n := d) (a := (u : ZMod d))
      (ha := u.isUnit) (b := (v : ZMod d))
  have hrewrite :
      (∑ χ : DirichletCharacter ℂ d,
        star (nativeDirichletEval d χ u) *
          nativeDirichletEval d χ v) =
      ∑ χ : DirichletCharacter ℂ d,
        χ ((u : ZMod d)⁻¹) * χ (v : ZMod d) := by
    refine Finset.sum_congr rfl fun χ hχ => ?_
    rw [hstar χ u]
    rfl
  rw [hrewrite]
  have hunit : ((u : ZMod d) = (v : ZMod d)) ↔ u = v := by
    constructor
    · intro huv
      exact Units.ext huv
    · intro huv
      simpa [huv]
  simpa only [hunit] using h

end Erdos687Jacobs.Spine.PAP687
