import LanglandsAssembly.SoftATierUniversalClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural
open SoftATierUniversalClosure

/-!
# Soft A-Tier Universal closure audit

The generic constructors below take their bridge data as ordinary arguments and
should expose no selected research axiom.

The selected forward closure should expose exactly the copied Cayley structural
endpoint and the two visible forward condition packages:

* `PotentiallyATierableGrandRHClosure.potentiallyATierableConditions`;
* `PotentiallyATierableUniversalClosure.potentiallyATierableUniversalForwardExtension`.

It must not depend on the separate `grandRHPlusPackage`, a direct
`UNIVERSAL_RH_PLUS` axiom, the registered Dedekind-RH inhabitant, or the optional
reverse-equivalence extension.  The latter is expected only in the two atlas
endpoints.
-/

/-- Generic formal properties remain parameterized by all bridge data. -/
example
    (A : IdentityPackage)
    (C :
      PotentiallyATierableUniversalClosure.ConditionalFormalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    SoftATierUniversalClosure.FormalProperties
      A C.universalFamily C.langlandsFamily :=
  formalPropertiesOfConditions C hDedekind

/-- The selected Universal-RH-plus root retains Dedekind RH as premise. -/
example :
    DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily →
      UNIVERSAL_RH_PLUS
        PotentiallyATierableUniversalClosure.selectedUniversalFamily :=
  SOFT_A_TIER_UNIVERSAL_RH_PLUS_CLOSURE

/-- The selected forward chain reaches Grand and Universal RH-plus together. -/
example :
    DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily →
      UNIVERSAL_RH_PLUS
          PotentiallyATierableUniversalClosure.selectedUniversalFamily ∧
      GRAND_RH_PLUS
          PotentiallyATierableGrandRHClosure.selectedLanglandsFamily :=
  SOFT_A_TIER_THREE_NODE_FORWARD_CLOSURE

/-- The complete formal-property investigation bundle is exposed. -/
example :
    DEDEKIND_RH PotentiallyATierableGrandRHClosure.selectedDedekindFamily →
      UNIVERSAL_RH_PLUS
          PotentiallyATierableUniversalClosure.selectedUniversalFamily ∧
      UniversalCayleyZeroLoss
          cayleyIdentities
          PotentiallyATierableUniversalClosure.selectedUniversalFamily ∧
      GRAND_RH_PLUS
          PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ∧
      FamilyAllSlopeQQRH
          PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ∧
      FamilyCofinalSlopeQQRH
          PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ∧
      FamilyCayleyZeroLoss
          cayleyIdentities
          PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ∧
      FamilyCayleySaturation
          cayleyIdentities
          PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ∧
      FamilyCayleyUnitEnergyPreservation
          cayleyIdentities
          PotentiallyATierableGrandRHClosure.selectedLanglandsFamily :=
  SOFT_A_TIER_FORMAL_PROPERTY_CLOSURE

/-- The optional reverse layer exposes all three RH-level equivalences. -/
example :
    (UNIVERSAL_RH_PLUS
        PotentiallyATierableUniversalClosure.selectedUniversalFamily ↔
      GRAND_RH_PLUS
        PotentiallyATierableGrandRHClosure.selectedLanglandsFamily) ∧
    (GRAND_RH_PLUS
        PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ↔
      DEDEKIND_RH
        PotentiallyATierableGrandRHClosure.selectedDedekindFamily) ∧
    (UNIVERSAL_RH_PLUS
        PotentiallyATierableUniversalClosure.selectedUniversalFamily ↔
      DEDEKIND_RH
        PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :=
  SOFT_A_TIER_THREE_NODE_EQUIVALENCE_ATLAS

/-- The optional reverse layer also exposes the complete Cayley normal form. -/
example :
    (UNIVERSAL_RH_PLUS
        PotentiallyATierableUniversalClosure.selectedUniversalFamily ↔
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
      GRAND_RH_PLUS
        PotentiallyATierableGrandRHClosure.selectedLanglandsFamily) ∧
    (GRAND_RH_PLUS
        PotentiallyATierableGrandRHClosure.selectedLanglandsFamily ↔
      DedekindCayleyZeroLoss
        cayleyIdentities
        PotentiallyATierableGrandRHClosure.selectedDedekindFamily) ∧
    (DedekindCayleyZeroLoss
        cayleyIdentities
        PotentiallyATierableGrandRHClosure.selectedDedekindFamily ↔
      DEDEKIND_RH
        PotentiallyATierableGrandRHClosure.selectedDedekindFamily) :=
  SOFT_A_TIER_CAYLEY_EQUIVALENCE_ATLAS

#print axioms LanglandsAssembly.SoftATierUniversalClosure.formalPropertiesOfTargets
#print axioms LanglandsAssembly.SoftATierUniversalClosure.formalPropertiesOfConditions
#print axioms LanglandsAssembly.SoftATierUniversalClosure.selectedFormalProperties
#print axioms LanglandsAssembly.SoftATierUniversalClosure.SOFT_A_TIER_UNIVERSAL_RH_PLUS_CLOSURE
#print axioms LanglandsAssembly.SoftATierUniversalClosure.SOFT_A_TIER_THREE_NODE_FORWARD_CLOSURE
#print axioms LanglandsAssembly.SoftATierUniversalClosure.SOFT_A_TIER_FORMAL_PROPERTY_CLOSURE
#print axioms LanglandsAssembly.SoftATierUniversalClosure.SOFT_A_TIER_THREE_NODE_EQUIVALENCE_ATLAS
#print axioms LanglandsAssembly.SoftATierUniversalClosure.SOFT_A_TIER_CAYLEY_EQUIVALENCE_ATLAS
#print axioms LanglandsAssembly.PotentiallyATierableGrandRHClosure.potentiallyATierableConditions
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.potentiallyATierableUniversalForwardExtension
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.potentiallyATierableReverseEquivalenceExtension

end LanglandsAssembly
