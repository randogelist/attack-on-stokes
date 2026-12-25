import Mathlib

/-!
PAP-687 prelean: compatibility of local residue data across
squarefree CRT coordinates.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- A family of local residue centers indexed by prime coordinates. -/
def LocalCenter (P : Type*) (q : P → ℕ) :=
  ∀ p, ZMod (q p)

/-- The CRT residue vector attached to a local center family. -/
def crtResidueVector
    {P : Type*} (q : P → ℕ) (b : LocalCenter P q) :
    (p : P) → ZMod (q p) :=
  b

/-- Pairwise local agreement is exactly equality of the restricted
residue coordinates. -/
theorem crtResidueVector_ext
    {P : Type*} (q : P → ℕ)
    (b₁ b₂ : LocalCenter P q)
    (h : ∀ p, b₁ p = b₂ p) :
    crtResidueVector q b₁ = crtResidueVector q b₂ := by
  funext p
  exact h p

/-- Coordinatewise equality follows from equality of CRT residue vectors. -/
theorem crtResidueVector_apply_eq
    {P : Type*} (q : P → ℕ)
    (b₁ b₂ : LocalCenter P q)
    (h : crtResidueVector q b₁ = crtResidueVector q b₂) :
    ∀ p, b₁ p = b₂ p := by
  intro p
  exact congrFun h p

end Erdos687Jacobs.Spine.PAP687
