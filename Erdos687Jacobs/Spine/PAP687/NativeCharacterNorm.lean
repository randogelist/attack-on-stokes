import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
PAP-687 prelean: attach the native unit-value norm theorem for
complex Dirichlet characters. This is an actual source-level
Mathlib endpoint, not a conjectural assumption.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Native Dirichlet-character values on units have norm one. -/
theorem nativeCharacter_unit_norm
    {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (u : (ZMod d)ˣ) :
    ‖χ (u : ZMod d)‖ = 1 :=
  DirichletCharacter.unit_norm_eq_one χ u

/-- The same result in the unit-group evaluation notation. -/
theorem nativeCharacter_unit_norm_eval
    {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (u : (ZMod d)ˣ) :
    ‖(χ (u : ZMod d) : ℂ)‖ = 1 :=
  nativeCharacter_unit_norm χ u

end Erdos687Jacobs.Spine.PAP687
