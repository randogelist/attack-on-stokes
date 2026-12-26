import TheEndOfRH.GrandRHGL12.Spine.Rows

/-!
# WX03 for the arithmetic GL₁ and GL₂ families

This joint endpoint retains analytic supply, the selected zero covers,
the rank-specific arithmetic estimates and selected GrandRH as hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace GrandRHGL12.Arithmetic.PreLean

open TheEndOfRH TheEndOfRH.RHAxioms

universe u

/-- One GrandRH hypothesis supplies both original WX03 conclusions. -/
theorem GL12_FIRST_CORRELATION (h₁ : OneInputs.{u}) (h₂ : TwoInputs.{u})
    (r₁ : ∀ (K : Type u) [Field K] [NumberField K], OneRows K)
    (r₂ : ∀ (K : Type u) [Field K] [NumberField K] (π : CuspTwo K), TwoRows π)
    (hg : GRAND_RH selectedFamilies.grand) :
    FirstCorrelation (gl1Family h₁) ∧ FirstCorrelation (gl2Family h₂) :=
  ⟨GL1_FIRST_CORRELATION h₁ r₁ hg, GL2_FIRST_CORRELATION h₂ r₂ hg⟩

end GrandRHGL12.Arithmetic.PreLean
end
