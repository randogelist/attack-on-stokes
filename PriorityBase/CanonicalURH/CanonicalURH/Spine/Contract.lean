import CanonicalURH.Spine.Downward
import CanonicalURH.Spine.Herglotz
import CanonicalURH.Spine.Langlands

/-! Compile checks for the fixed specialization. Each registry in this file
is a bound input. These examples do not export a fixed registry or theorem. -/
set_option autoImplicit false
noncomputable section
namespace CanonicalURH

variable {D : Type*} (canonicalRegistry : URH.Registry D)

example : URH.Canonical canonicalRegistry = canonicalRegistry.CompleteURH := rfl
example : URH.Arithmetic canonicalRegistry = canonicalRegistry.Arithmetic := rfl
example : URH.Total canonicalRegistry = canonicalRegistry.Total := rfl
example : URH.Mark canonicalRegistry = canonicalRegistry.marks := rfl
example : URH.Selected =
    TheEndOfRH.UNIVERSAL_RH TheEndOfRH.RHAxioms.selectedUniversal := rfl
example (C : Set ℂ) (t : ℕ) :
    URH.Herglotz.observation C t = CanonicalURH.observation C t := rfl

example :
    URH.Canonical canonicalRegistry ↔ URH.Total canonicalRegistry ∧
      TheEndOfRH.UNIVERSAL_RH (CanonicalURH.imageFamily (URH.Mark canonicalRegistry)) :=
  and_congr Iff.rfl (CanonicalURH.full_image canonicalRegistry.marks)

/-- Check the fixed-time criterion, retaining the motivic remainder. -/
example (s : canonicalRegistry.Inputs) (c : canonicalRegistry.ClassicalTotal)
    (h : CanonicalURH.Twists (canonicalRegistry.zeros .cusp)) :
    URH.Canonical canonicalRegistry ↔ canonicalRegistry.MotiveTotal ∧
      URH.Herglotz.energy (canonicalRegistry.zeros .cusp) 0 = 0 ∧
      URH.Line (canonicalRegistry.zeros .motive \ canonicalRegistry.zeros .cusp) :=
  URH.Herglotz.canonical_iff canonicalRegistry s c h 0

/-- A sufficient route to the goal. The three substantive inputs are not
discharged by the equivalence itself. -/
example (p : canonicalRegistry.ClassicalData)
    (c : canonicalRegistry.ClassicalTotal)
    (laws : canonicalRegistry.CuspLaws)
    (seed : ∃ z ∈ canonicalRegistry.zeros .cusp, z.re = 1/2)
    (existence : canonicalRegistry.MotiveTotal)
    (quiet : URH.Herglotz.energy (canonicalRegistry.zeros .cusp) 0 = 0)
    (rest : URH.Line (canonicalRegistry.zeros .motive \ canonicalRegistry.zeros .cusp)) :
    URH.Canonical canonicalRegistry :=
  (URH.Herglotz.canonical_iff canonicalRegistry (canonicalRegistry.classical_inputs p)
    c (canonicalRegistry.cusp_twists c laws seed) 0).mpr ⟨existence, quiet, rest⟩

end CanonicalURH
end
