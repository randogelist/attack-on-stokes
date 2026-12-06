import LanglandsAssembly.NativeImports.GrandRH

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierGrandRHClosure

open ATierGrandRHStructural
open PotentiallyATierableGrandRHClosure

/-!
# Legacy selected Grand-RH Soft-A compatibility surface

The generic construction now lives in `NativeImports.GrandRH`.  This module
retains only the historical selected-family names and conditional capstones for
provenance and compatibility.
-/

/-- Compatibility alias for the strict parameterized property record. -/
abbrev FormalProperties := NativeImports.GrandRHFormalProperties

/-- Compatibility constructor routed through the strict implementation. -/
def formalPropertiesOfGrandRHPlus
    (A : IdentityPackage) {F : LanglandsFamily}
    (hGrand : GRAND_RH_PLUS F) :
    FormalProperties A F :=
  NativeImports.GRAND_RH_FORMAL_PROPERTIES A hGrand

/-- Compatibility constructor from explicit Dedekind transfer conditions. -/
def formalPropertiesOfConditions
    {A : IdentityPackage}
    (C : ConditionalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    FormalProperties A C.langlandsFamily :=
  NativeImports.DEDEKIND_TO_GRAND_RH_FORMAL_PROPERTIES C hDedekind

/-- Formal consequence bundle for the selected potentially A-Tierable conditions. -/
abbrev SelectedFormalProperties :=
  FormalProperties cayleyIdentities selectedLanglandsFamily

/-- Selected consequence object, still parametrized by a Dedekind-RH proof. -/
def selectedFormalProperties
    (hDedekind : DEDEKIND_RH selectedDedekindFamily) :
    SelectedFormalProperties :=
  formalPropertiesOfConditions potentiallyATierableConditions hDedekind

/-- Historical selected conditional endpoint. -/
theorem SOFT_A_TIER_GRAND_RH_PLUS_CLOSURE :
    DEDEKIND_RH selectedDedekindFamily →
      GRAND_RH_PLUS selectedLanglandsFamily :=
  NativeImports.DEDEKIND_TO_GRAND_RH_PLUS potentiallyATierableConditions

/-- Historical proposition-level capstone. -/
theorem SOFT_A_TIER_FORMAL_PROPERTY_CLOSURE :
    DEDEKIND_RH selectedDedekindFamily →
      GRAND_RH_PLUS selectedLanglandsFamily ∧
      FamilyAllSlopeQQRH selectedLanglandsFamily ∧
      FamilyCofinalSlopeQQRH selectedLanglandsFamily ∧
      FamilyCayleyZeroLoss cayleyIdentities selectedLanglandsFamily ∧
      FamilyCayleySaturation cayleyIdentities selectedLanglandsFamily ∧
      FamilyCayleyUnitEnergyPreservation
        cayleyIdentities selectedLanglandsFamily := by
  intro hDedekind
  let P : SelectedFormalProperties := selectedFormalProperties hDedekind
  exact ⟨P.grandRHPlus, P.allSlopeQQRH, P.cofinalSlopeQQRH,
    P.cayleyZeroLoss, P.cayleySaturation,
    P.cayleyUnitEnergyPreservation⟩

end SoftATierGrandRHClosure
end LanglandsAssembly
