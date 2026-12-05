import LanglandsAssembly.SoftATierUniversalClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierClosureContract

open ATierGrandRHStructural

/-!
# Soft A-Tier closure contract

This module freezes the project meaning of Soft A-Tier closure.

A Soft A-Tier package contains potentially A-Tierable construction data and a
kernel term deriving the registered investigation properties from an explicit
Dedekind-RH premise.  It does not contain a proof of Dedekind RH and it does not
store `GRAND_RH_PLUS` or `UNIVERSAL_RH_PLUS` as unconditional fields.

Consequently, the selected package is useful for formal replacement and
further investigation without claiming an unconditional solution of any RH
node.
-/

/--
A research package whose unresolved mathematical content is isolated in the
forward bridge conditions.  The closure itself is a theorem from the visible
Dedekind-RH premise.
-/
structure InvestigationPackage (A : IdentityPackage) where
  conditions :
    _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
      ConditionalFormalClosureConditions A
  derive :
    DEDEKIND_RH conditions.dedekindFamily →
      _root_.LanglandsAssembly.SoftATierUniversalClosure.FormalProperties
        A conditions.universalFamily conditions.langlandsFamily

/-- Any explicit forward-condition object canonically yields a Soft A-Tier package. -/
def InvestigationPackage.ofConditions
    {A : IdentityPackage}
    (C :
      _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
        ConditionalFormalClosureConditions A) :
    InvestigationPackage A where
  conditions := C
  derive :=
    _root_.LanglandsAssembly.SoftATierUniversalClosure.
      formalPropertiesOfConditions C

/-- The copied Cayley identity endpoint used by the selected package. -/
abbrev cayleyIdentities : IdentityPackage :=
  _root_.LanglandsAssembly.SoftATierUniversalClosure.cayleyIdentities

/-- The exact proposition classified as the selected Soft A-Tier closure. -/
def SelectedClosureStatement : Prop :=
  DEDEKIND_RH
      _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
        selectedDedekindFamily →
    _root_.LanglandsAssembly.SoftATierUniversalClosure.
      SelectedFormalProperties

/-- The selected package uses only the visible potentially A-Tierable forward conditions. -/
def selectedInvestigationPackage : InvestigationPackage cayleyIdentities :=
  InvestigationPackage.ofConditions
    _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
      selectedConditionalFormalClosureConditions

/-- A package exists without asserting the truth of its Dedekind-RH premise. -/
theorem SOFT_A_TIER_INVESTIGATION_PACKAGE :
    Nonempty (InvestigationPackage cayleyIdentities) :=
  ⟨selectedInvestigationPackage⟩

/-- The named Soft A-Tier closure statement. -/
theorem SOFT_A_TIER_CLOSURE : SelectedClosureStatement :=
  selectedInvestigationPackage.derive

/-- Conditional Universal-RH-plus endpoint projected from the closure package. -/
theorem SOFT_A_TIER_UNIVERSAL_RH_PLUS
    (hDedekind :
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :
    UNIVERSAL_RH_PLUS
      _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
        selectedUniversalFamily :=
  (SOFT_A_TIER_CLOSURE hDedekind).universalRHPlus

/-- Conditional universal Cayley zero-loss endpoint. -/
theorem SOFT_A_TIER_UNIVERSAL_CAYLEY_ZERO_LOSS
    (hDedekind :
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :
    UniversalCayleyZeroLoss
      cayleyIdentities
      _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
        selectedUniversalFamily :=
  (SOFT_A_TIER_CLOSURE hDedekind).universalCayleyZeroLoss

/-- Conditional GrandRH-plus endpoint projected from the closure package. -/
theorem SOFT_A_TIER_GRAND_RH_PLUS
    (hDedekind :
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :
    GRAND_RH_PLUS
      _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
        selectedLanglandsFamily :=
  (SOFT_A_TIER_CLOSURE hDedekind).grand.grandRHPlus

/-- Conditional all-slope family QQRH endpoint. -/
theorem SOFT_A_TIER_ALL_SLOPE_QQRH
    (hDedekind :
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :
    FamilyAllSlopeQQRH
      _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
        selectedLanglandsFamily :=
  (SOFT_A_TIER_CLOSURE hDedekind).grand.allSlopeQQRH

/-- Conditional cofinal-slope family QQRH endpoint. -/
theorem SOFT_A_TIER_COFINAL_SLOPE_QQRH
    (hDedekind :
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :
    FamilyCofinalSlopeQQRH
      _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
        selectedLanglandsFamily :=
  (SOFT_A_TIER_CLOSURE hDedekind).grand.cofinalSlopeQQRH

/-- Conditional family Cayley zero-loss endpoint. -/
theorem SOFT_A_TIER_FAMILY_CAYLEY_ZERO_LOSS
    (hDedekind :
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :
    FamilyCayleyZeroLoss
      cayleyIdentities
      _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
        selectedLanglandsFamily :=
  (SOFT_A_TIER_CLOSURE hDedekind).grand.cayleyZeroLoss

/-- Conditional family Cayley saturation endpoint. -/
theorem SOFT_A_TIER_FAMILY_CAYLEY_SATURATION
    (hDedekind :
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :
    FamilyCayleySaturation
      cayleyIdentities
      _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
        selectedLanglandsFamily :=
  (SOFT_A_TIER_CLOSURE hDedekind).grand.cayleySaturation

/-- Conditional family unit-energy preservation endpoint. -/
theorem SOFT_A_TIER_FAMILY_UNIT_ENERGY_PRESERVATION
    (hDedekind :
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :
    FamilyCayleyUnitEnergyPreservation
      cayleyIdentities
      _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
        selectedLanglandsFamily :=
  (SOFT_A_TIER_CLOSURE hDedekind).grand.cayleyUnitEnergyPreservation

/--
Optional replacement atlas.  It uses the separately visible reverse bridge
conditions and asserts equivalences only; it does not assert an RH node.
-/
theorem SOFT_A_TIER_REPLACEMENT_EQUIVALENCE_ATLAS :
    (UNIVERSAL_RH_PLUS
        _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
          selectedUniversalFamily ↔
      GRAND_RH_PLUS
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedLanglandsFamily) ∧
    (GRAND_RH_PLUS
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedLanglandsFamily ↔
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) ∧
    (UNIVERSAL_RH_PLUS
        _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
          selectedUniversalFamily ↔
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :=
  _root_.LanglandsAssembly.SoftATierUniversalClosure.
    SOFT_A_TIER_THREE_NODE_EQUIVALENCE_ATLAS

end SoftATierClosureContract
end LanglandsAssembly
