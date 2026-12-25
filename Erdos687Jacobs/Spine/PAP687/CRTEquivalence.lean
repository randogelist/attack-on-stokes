import Mathlib

/-!
PAP-687 prelean: CRT equivalence receiver for pairwise-coprime
local moduli. The native Chinese-remainder map and its inverse
are supplied as explicit equivalence data.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P : Type*} [Fintype P]
variable (q : P → ℕ)

/-- Product of local residue rings. -/
abbrev CRTLocal := ∀ p : P, ZMod (q p)

/-- Global modulus for the local system. -/
def CRTModulus : ℕ := ∏ p : P, q p

/-- A CRT equivalence between the global residue ring and
the dependent product of local residue rings. -/
structure CRTEquivalence where
  toLocal : ZMod (CRTModulus q) →* CRTLocal q
  invLocal : CRTLocal q →* ZMod (CRTModulus q)
  left_inv : Function.LeftInverse invLocal toLocal
  right_inv : Function.RightInverse invLocal toLocal

/-- The CRT maps are inverse bijections. -/
theorem crtEquivalence_bijective (C : CRTEquivalence q) :
    Function.Bijective C.toLocal :=
  ⟨C.left_inv.injective, C.right_inv.surjective⟩

/-- The global residue is uniquely determined by its local coordinates. -/
theorem crtEquivalence_ext (C : CRTEquivalence q)
    (x y : ZMod (CRTModulus q))
    (h : C.toLocal x = C.toLocal y) : x = y :=
  C.left_inv h

end Erdos687Jacobs.Spine.PAP687
