import LanglandsAssembly.SoftATierClosureContract

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural
open SoftATierClosureContract

/-!
# Soft A-Tier closure contract audit

The generic package constructor takes every bridge condition as an ordinary
argument.  The selected package may expose the copied Cayley identity endpoint
and the two visible forward-condition axioms, but it must not expose a direct
GrandRH-plus axiom, a direct Universal-RH-plus axiom, or the registered
Dedekind-RH inhabitant.

The reverse-equivalence extension is expected only in the optional replacement
atlas, never in the forward closure or its projected investigation endpoints.
-/

/-- Generic package construction remains parameterized by its conditions. -/
example
    (A : IdentityPackage)
    (C :
      _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
        ConditionalFormalClosureConditions A) :
    InvestigationPackage A :=
  InvestigationPackage.ofConditions C

/-- The selected package exists without discharging Dedekind RH. -/
example : Nonempty (InvestigationPackage cayleyIdentities) :=
  SOFT_A_TIER_INVESTIGATION_PACKAGE

/-- Exact selected Soft A-Tier closure statement. -/
example : SelectedClosureStatement :=
  SOFT_A_TIER_CLOSURE

/-- Universal-RH-plus remains conditional on the visible Dedekind-RH premise. -/
example
    (hDedekind :
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :
    UNIVERSAL_RH_PLUS
      _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
        selectedUniversalFamily :=
  SOFT_A_TIER_UNIVERSAL_RH_PLUS hDedekind

/-- GrandRH-plus remains conditional on the same premise. -/
example
    (hDedekind :
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :
    GRAND_RH_PLUS
      _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
        selectedLanglandsFamily :=
  SOFT_A_TIER_GRAND_RH_PLUS hDedekind

/-- The family QQRH investigation endpoints are projected from the package. -/
example
    (hDedekind :
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :
    FamilyAllSlopeQQRH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedLanglandsFamily ∧
      FamilyCofinalSlopeQQRH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedLanglandsFamily :=
  ⟨SOFT_A_TIER_ALL_SLOPE_QQRH hDedekind,
    SOFT_A_TIER_COFINAL_SLOPE_QQRH hDedekind⟩

/-- The Cayley investigation endpoints are projected from the same package. -/
example
    (hDedekind :
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :
    UniversalCayleyZeroLoss
        cayleyIdentities
        _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
          selectedUniversalFamily ∧
      FamilyCayleyZeroLoss
        cayleyIdentities
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedLanglandsFamily ∧
      FamilyCayleySaturation
        cayleyIdentities
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedLanglandsFamily ∧
      FamilyCayleyUnitEnergyPreservation
        cayleyIdentities
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedLanglandsFamily :=
  ⟨SOFT_A_TIER_UNIVERSAL_CAYLEY_ZERO_LOSS hDedekind,
    SOFT_A_TIER_FAMILY_CAYLEY_ZERO_LOSS hDedekind,
    SOFT_A_TIER_FAMILY_CAYLEY_SATURATION hDedekind,
    SOFT_A_TIER_FAMILY_UNIT_ENERGY_PRESERVATION hDedekind⟩

/-- The optional atlas asserts equivalence structure, not unconditional truth. -/
example :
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
  SOFT_A_TIER_REPLACEMENT_EQUIVALENCE_ATLAS

#print axioms LanglandsAssembly.SoftATierClosureContract.InvestigationPackage.ofConditions
#print axioms LanglandsAssembly.SoftATierClosureContract.selectedInvestigationPackage
#print axioms LanglandsAssembly.SoftATierClosureContract.SOFT_A_TIER_INVESTIGATION_PACKAGE
#print axioms LanglandsAssembly.SoftATierClosureContract.SOFT_A_TIER_CLOSURE
#print axioms LanglandsAssembly.SoftATierClosureContract.SOFT_A_TIER_UNIVERSAL_RH_PLUS
#print axioms LanglandsAssembly.SoftATierClosureContract.SOFT_A_TIER_UNIVERSAL_CAYLEY_ZERO_LOSS
#print axioms LanglandsAssembly.SoftATierClosureContract.SOFT_A_TIER_GRAND_RH_PLUS
#print axioms LanglandsAssembly.SoftATierClosureContract.SOFT_A_TIER_ALL_SLOPE_QQRH
#print axioms LanglandsAssembly.SoftATierClosureContract.SOFT_A_TIER_COFINAL_SLOPE_QQRH
#print axioms LanglandsAssembly.SoftATierClosureContract.SOFT_A_TIER_FAMILY_CAYLEY_ZERO_LOSS
#print axioms LanglandsAssembly.SoftATierClosureContract.SOFT_A_TIER_FAMILY_CAYLEY_SATURATION
#print axioms LanglandsAssembly.SoftATierClosureContract.SOFT_A_TIER_FAMILY_UNIT_ENERGY_PRESERVATION
#print axioms LanglandsAssembly.SoftATierClosureContract.SOFT_A_TIER_REPLACEMENT_EQUIVALENCE_ATLAS
#print axioms LanglandsAssembly.PotentiallyATierableGrandRHClosure.potentiallyATierableConditions
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.potentiallyATierableUniversalForwardExtension
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.potentiallyATierableReverseEquivalenceExtension

end LanglandsAssembly
