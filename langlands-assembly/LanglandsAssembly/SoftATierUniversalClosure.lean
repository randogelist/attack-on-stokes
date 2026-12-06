import LanglandsAssembly.NativeImports.Universal

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierUniversalClosure

open ATierGrandRHStructural

/-!
# Legacy selected Universal/Grand Soft-A compatibility surface

The generic construction now lives in `NativeImports.Universal`.  This module
retains only the historical selected-family names, conditional capstones, and
optional selected equivalence atlases.
-/

/-- Compatibility alias for the strict Universal/Grand property record. -/
abbrev FormalProperties := NativeImports.UniversalFormalProperties

/-- Compatibility constructor routed through the strict implementation. -/
def formalPropertiesOfTargets
    (A : IdentityPackage)
    {U : UniversalCompletedLFamily} {F : LanglandsFamily}
    (hUniversal : UNIVERSAL_RH_PLUS U)
    (hGrand : GRAND_RH_PLUS F) :
    FormalProperties A U F :=
  NativeImports.UNIVERSAL_GRAND_FORMAL_PROPERTIES A hUniversal hGrand

/-- Compatibility constructor from explicit forward conditions. -/
def formalPropertiesOfConditions
    {A : IdentityPackage}
    (C : PotentiallyATierableUniversalClosure.ConditionalFormalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    FormalProperties A C.universalFamily C.langlandsFamily :=
  NativeImports.DEDEKIND_TO_UNIVERSAL_GRAND_FORMAL_PROPERTIES C hDedekind

/-- The selected copied Cayley structural endpoint. -/
abbrev cayleyIdentities : IdentityPackage :=
  PotentiallyATierableUniversalClosure.cayleyIdentities

/-- The selected formal-property bundle. -/
abbrev SelectedFormalProperties :=
  FormalProperties
    cayleyIdentities
    PotentiallyATierableUniversalClosure.selectedUniversalFamily
    PotentiallyATierableGrandRHClosure.selectedLanglandsFamily

/-- Selected consequence object, still parametrized by the visible
Dedekind-RH premise. -/
def selectedFormalProperties
    (hDedekind :
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    SelectedFormalProperties :=
  formalPropertiesOfConditions
    PotentiallyATierableUniversalClosure.selectedConditionalFormalClosureConditions
    hDedekind

/-- Historical selected Universal-RH-plus conditional closure. -/
theorem SOFT_A_TIER_UNIVERSAL_RH_PLUS_CLOSURE :
    DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily →
      UNIVERSAL_RH_PLUS PotentiallyATierableUniversalClosure.selectedUniversalFamily :=
  NativeImports.DEDEKIND_TO_UNIVERSAL_RH_PLUS
    PotentiallyATierableUniversalClosure.selectedConditionalFormalClosureConditions

/-- The same premise reaches both RH-plus target nodes. -/
theorem SOFT_A_TIER_THREE_NODE_FORWARD_CLOSURE :
    DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily →
      UNIVERSAL_RH_PLUS PotentiallyATierableUniversalClosure.selectedUniversalFamily ∧
      GRAND_RH_PLUS PotentiallyATierableGrandRHClosure.selectedLanglandsFamily :=
  NativeImports.DEDEKIND_TO_UNIVERSAL_AND_GRAND_RH_PLUS
    PotentiallyATierableUniversalClosure.selectedConditionalFormalClosureConditions

/-- Historical selected formal-property capstone. -/
theorem SOFT_A_TIER_FORMAL_PROPERTY_CLOSURE :
    DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily →
      UNIVERSAL_RH_PLUS PotentiallyATierableUniversalClosure.selectedUniversalFamily ∧
      UniversalCayleyZeroLoss
          cayleyIdentities
          PotentiallyATierableUniversalClosure.selectedUniversalFamily ∧
      GRAND_RH_PLUS PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ∧
      FamilyAllSlopeQQRH PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ∧
      FamilyCofinalSlopeQQRH PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ∧
      FamilyCayleyZeroLoss
          cayleyIdentities
          PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ∧
      FamilyCayleySaturation
          cayleyIdentities
          PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ∧
      FamilyCayleyUnitEnergyPreservation
          cayleyIdentities
          PotentiallyATierableGrandRHClosure.selectedLanglandsFamily := by
  intro hDedekind
  let P : SelectedFormalProperties := selectedFormalProperties hDedekind
  exact ⟨P.universalRHPlus, P.universalCayleyZeroLoss,
    P.grand.grandRHPlus, P.grand.allSlopeQQRH,
    P.grand.cofinalSlopeQQRH, P.grand.cayleyZeroLoss,
    P.grand.cayleySaturation,
    P.grand.cayleyUnitEnergyPreservation⟩

/-- Historical selected three-node equivalence atlas. -/
theorem SOFT_A_TIER_THREE_NODE_EQUIVALENCE_ATLAS :
    (UNIVERSAL_RH_PLUS PotentiallyATierableUniversalClosure.selectedUniversalFamily ↔
      GRAND_RH_PLUS PotentiallyATierableGrandRHClosure.selectedLanglandsFamily) ∧
    (GRAND_RH_PLUS PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ↔
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) ∧
    (UNIVERSAL_RH_PLUS PotentiallyATierableUniversalClosure.selectedUniversalFamily ↔
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :=
  PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_THREE_NODE_EQUIVALENCE

/-- Historical selected Cayley-normal equivalence atlas. -/
theorem SOFT_A_TIER_CAYLEY_EQUIVALENCE_ATLAS :
    (UNIVERSAL_RH_PLUS PotentiallyATierableUniversalClosure.selectedUniversalFamily ↔
      UniversalCayleyZeroLoss
        cayleyIdentities
        PotentiallyATierableUniversalClosure.selectedUniversalFamily) ∧
    (UniversalCayleyZeroLoss
        cayleyIdentities
        PotentiallyATierableUniversalClosure.selectedUniversalFamily ↔
      FamilyCayleyZeroLoss
        cayleyIdentities
        PotentiallyATierableGrandRHClosure.selectedLanglandsFamily) ∧
    (FamilyCayleyZeroLoss
        cayleyIdentities
        PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ↔
      GRAND_RH_PLUS PotentiallyATierableGrandRHClosure.selectedLanglandsFamily) ∧
    (GRAND_RH_PLUS PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ↔
      DedekindCayleyZeroLoss
        cayleyIdentities
        PotentiallyATierableGrandRHClosure.selectedDedekindFamily) ∧
    (DedekindCayleyZeroLoss
        cayleyIdentities
        PotentiallyATierableGrandRHClosure.selectedDedekindFamily ↔
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :=
  UniversalGrandDedekindFullEquivalenceChain.adjacentComponents
    PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_FULL_EQUIVALENCE_CHAIN

end SoftATierUniversalClosure
end LanglandsAssembly
