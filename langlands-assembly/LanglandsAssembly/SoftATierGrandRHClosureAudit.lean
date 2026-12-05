import LanglandsAssembly.SoftATierGrandRHClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open PotentiallyATierableGrandRHClosure
open SoftATierGrandRHClosure

/-- The selected Soft-A capstone retains Dedekind RH as its premise. -/
example :
    DEDEKIND_RH selectedDedekindFamily →
      GRAND_RH_PLUS selectedLanglandsFamily :=
  SOFT_A_TIER_GRAND_RH_PLUS_CLOSURE

/-- The same premise yields the complete formal investigation bundle. -/
example :
    DEDEKIND_RH selectedDedekindFamily →
      GRAND_RH_PLUS selectedLanglandsFamily ∧
      FamilyAllSlopeQQRH selectedLanglandsFamily ∧
      FamilyCofinalSlopeQQRH selectedLanglandsFamily ∧
      FamilyCayleyZeroLoss cayleyIdentities selectedLanglandsFamily ∧
      FamilyCayleySaturation cayleyIdentities selectedLanglandsFamily ∧
      FamilyCayleyUnitEnergyPreservation
        cayleyIdentities selectedLanglandsFamily :=
  SOFT_A_TIER_FORMAL_PROPERTY_CLOSURE

/-
The generic constructors should have no selected bridge axiom.  The selected
capstones should expose only the A-Tierable Cayley adapter and the visible
potentially-A-Tierable condition package, never the separate GrandRH target
axiom or the registered Dedekind-RH inhabitant.
-/
#print axioms LanglandsAssembly.SoftATierGrandRHClosure.formalPropertiesOfGrandRHPlus
#print axioms LanglandsAssembly.SoftATierGrandRHClosure.formalPropertiesOfConditions
#print axioms LanglandsAssembly.SoftATierGrandRHClosure.selectedFormalProperties
#print axioms LanglandsAssembly.SoftATierGrandRHClosure.SOFT_A_TIER_GRAND_RH_PLUS_CLOSURE
#print axioms LanglandsAssembly.SoftATierGrandRHClosure.SOFT_A_TIER_FORMAL_PROPERTY_CLOSURE

end LanglandsAssembly
