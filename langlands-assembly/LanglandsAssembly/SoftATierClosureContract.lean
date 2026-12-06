import LanglandsAssembly.NativeImports.ClosureContract

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierClosureContract

open ATierGrandRHStructural

/-!
# Legacy selected Soft-A closure compatibility surface

The generic investigation package and all projections now live in
`NativeImports.ClosureContract`.  This module retains only the historical
selected-family names, selected package, and optional selected equivalence
atlas.
-/

/-- Compatibility alias for the strict parameterized investigation package. -/
abbrev InvestigationPackage (A : IdentityPackage) :=
  NativeImports.InvestigationPackage A

namespace InvestigationPackage

/-- Compatibility constructor routed through the strict implementation. -/
def ofConditions
    {A : IdentityPackage}
    (C : PotentiallyATierableUniversalClosure.ConditionalFormalClosureConditions A) :
    InvestigationPackage A :=
  NativeImports.InvestigationPackage.ofConditions C

end InvestigationPackage

/-- The selected Cayley identity package used by the historical wrapper. -/
abbrev cayleyIdentities : IdentityPackage :=
  PotentiallyATierableUniversalClosure.cayleyIdentities

/-- The selected formal-property result type. -/
abbrev SelectedFormalProperties :=
  NativeImports.UniversalFormalProperties
    cayleyIdentities
    PotentiallyATierableUniversalClosure.selectedUniversalFamily
    PotentiallyATierableGrandRHClosure.selectedLanglandsFamily

/-- The exact proposition classified as the selected Soft-A closure. -/
def SelectedClosureStatement : Prop :=
  DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily →
    SelectedFormalProperties

/-- The historical selected package uses the visible selected forward
conditions but the strict generic constructor. -/
def selectedInvestigationPackage : InvestigationPackage cayleyIdentities :=
  InvestigationPackage.ofConditions
    PotentiallyATierableUniversalClosure.selectedConditionalFormalClosureConditions

/-- A package exists without asserting its Dedekind-RH premise. -/
theorem SOFT_A_TIER_INVESTIGATION_PACKAGE :
    Nonempty (InvestigationPackage cayleyIdentities) :=
  ⟨selectedInvestigationPackage⟩

/-- Historical selected closure statement. -/
theorem SOFT_A_TIER_CLOSURE : SelectedClosureStatement :=
  selectedInvestigationPackage.derive

/-- Conditional Universal-RH-plus projection. -/
theorem SOFT_A_TIER_UNIVERSAL_RH_PLUS
    (hDedekind :
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    UNIVERSAL_RH_PLUS PotentiallyATierableUniversalClosure.selectedUniversalFamily :=
  NativeImports.INVESTIGATION_PACKAGE_TO_UNIVERSAL_RH_PLUS
    selectedInvestigationPackage hDedekind

/-- Conditional universal Cayley zero-loss projection. -/
theorem SOFT_A_TIER_UNIVERSAL_CAYLEY_ZERO_LOSS
    (hDedekind :
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    UniversalCayleyZeroLoss
      cayleyIdentities
      PotentiallyATierableUniversalClosure.selectedUniversalFamily :=
  NativeImports.INVESTIGATION_PACKAGE_TO_UNIVERSAL_CAYLEY_ZERO_LOSS
    selectedInvestigationPackage hDedekind

/-- Conditional Grand-RH-plus projection. -/
theorem SOFT_A_TIER_GRAND_RH_PLUS
    (hDedekind :
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    GRAND_RH_PLUS PotentiallyATierableGrandRHClosure.selectedLanglandsFamily :=
  NativeImports.INVESTIGATION_PACKAGE_TO_GRAND_RH_PLUS
    selectedInvestigationPackage hDedekind

/-- Conditional all-slope family QQRH projection. -/
theorem SOFT_A_TIER_ALL_SLOPE_QQRH
    (hDedekind :
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    FamilyAllSlopeQQRH PotentiallyATierableGrandRHClosure.selectedLanglandsFamily :=
  NativeImports.INVESTIGATION_PACKAGE_TO_ALL_SLOPE_QQRH
    selectedInvestigationPackage hDedekind

/-- Conditional cofinal-slope family QQRH projection. -/
theorem SOFT_A_TIER_COFINAL_SLOPE_QQRH
    (hDedekind :
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    FamilyCofinalSlopeQQRH PotentiallyATierableGrandRHClosure.selectedLanglandsFamily :=
  (SOFT_A_TIER_CLOSURE hDedekind).grand.cofinalSlopeQQRH

/-- Conditional family Cayley zero-loss projection. -/
theorem SOFT_A_TIER_FAMILY_CAYLEY_ZERO_LOSS
    (hDedekind :
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    FamilyCayleyZeroLoss
      cayleyIdentities
      PotentiallyATierableGrandRHClosure.selectedLanglandsFamily :=
  (SOFT_A_TIER_CLOSURE hDedekind).grand.cayleyZeroLoss

/-- Conditional family Cayley saturation projection. -/
theorem SOFT_A_TIER_FAMILY_CAYLEY_SATURATION
    (hDedekind :
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    FamilyCayleySaturation
      cayleyIdentities
      PotentiallyATierableGrandRHClosure.selectedLanglandsFamily :=
  (SOFT_A_TIER_CLOSURE hDedekind).grand.cayleySaturation

/-- Conditional family unit-energy preservation projection. -/
theorem SOFT_A_TIER_FAMILY_UNIT_ENERGY_PRESERVATION
    (hDedekind :
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :
    FamilyCayleyUnitEnergyPreservation
      cayleyIdentities
      PotentiallyATierableGrandRHClosure.selectedLanglandsFamily :=
  (SOFT_A_TIER_CLOSURE hDedekind).grand.cayleyUnitEnergyPreservation

/-- Historical selected replacement equivalence atlas. -/
theorem SOFT_A_TIER_REPLACEMENT_EQUIVALENCE_ATLAS :
    (UNIVERSAL_RH_PLUS PotentiallyATierableUniversalClosure.selectedUniversalFamily ↔
      GRAND_RH_PLUS PotentiallyATierableGrandRHClosure.selectedLanglandsFamily) ∧
    (GRAND_RH_PLUS PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ↔
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) ∧
    (UNIVERSAL_RH_PLUS PotentiallyATierableUniversalClosure.selectedUniversalFamily ↔
      DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :=
  PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_THREE_NODE_EQUIVALENCE

end SoftATierClosureContract
end LanglandsAssembly
