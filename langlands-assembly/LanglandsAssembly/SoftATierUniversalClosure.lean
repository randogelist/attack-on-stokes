import LanglandsAssembly.PotentiallyATierableUniversalClosure
import LanglandsAssembly.SoftATierGrandRHClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierUniversalClosure

open ATierGrandRHStructural

/-!
# Soft A-Tier Universal/Grand/Dedekind closure

This module gives the complete Soft A-Tier investigation surface above the
potentially A-Tierable bridge conditions.

The primary capstone remains conditional:

`DEDEKIND_RH K -> GRAND_RH_PLUS F -> UNIVERSAL_RH_PLUS U`.

Dedekind RH is visible in the theorem type.  Neither `GRAND_RH_PLUS` nor
`UNIVERSAL_RH_PLUS` is admitted as a target axiom.  The selected theorem uses
only the copied Cayley identity endpoint and the visible forward bridge
condition packages.  Optional reverse embeddings are used only by the separate
equivalence atlas.
-/

/--
Formal properties available for investigation once the two RH-plus targets have
been derived.  The Grand-family package includes all-slope QQRH, cofinal-slope
QQRH, Cayley zero loss, Cayley saturation, and unit-energy preservation.
-/
structure FormalProperties
    (A : IdentityPackage) (U : UniversalCompletedLFamily)
    (F : LanglandsFamily) where
  universalRHPlus : UNIVERSAL_RH_PLUS U
  universalCayleyZeroLoss : UniversalCayleyZeroLoss A U
  grand : SoftATierGrandRHClosure.FormalProperties A F

/-- Package the universal and Grand formal properties from their two targets. -/
def formalPropertiesOfTargets
    (A : IdentityPackage)
    {U : UniversalCompletedLFamily} {F : LanglandsFamily}
    (hUniversal : UNIVERSAL_RH_PLUS U)
    (hGrand : GRAND_RH_PLUS F) :
    FormalProperties A U F where
  universalRHPlus := hUniversal
  universalCayleyZeroLoss :=
    (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss A U).mp hUniversal
  grand :=
    SoftATierGrandRHClosure.formalPropertiesOfGrandRHPlus A hGrand

/--
Generic Soft A-Tier constructor.  Every unresolved bridge object is an explicit
field of `C`; Dedekind RH is the only proposition premise.
-/
def formalPropertiesOfConditions
    {A : IdentityPackage}
    (C :
      _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
        ConditionalFormalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    FormalProperties A C.universalFamily C.langlandsFamily := by
  have hGrand : GRAND_RH_PLUS C.langlandsFamily :=
    _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
      DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_FORWARD_CONDITIONS C hDedekind
  have hUniversal : UNIVERSAL_RH_PLUS C.universalFamily :=
    _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
      GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS_OF_FORWARD_CONDITIONS C hGrand
  exact formalPropertiesOfTargets A hUniversal hGrand

/-- The selected copied Cayley structural endpoint. -/
abbrev cayleyIdentities : IdentityPackage :=
  _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.cayleyIdentities

/-- The selected formal-property bundle. -/
abbrev SelectedFormalProperties :=
  FormalProperties
    cayleyIdentities
    _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
      selectedUniversalFamily
    _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
      selectedLanglandsFamily

/--
Selected Soft A-Tier formal properties, still parameterized by the visible
Dedekind-RH premise.
-/
def selectedFormalProperties
    (hDedekind :
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :
    SelectedFormalProperties :=
  formalPropertiesOfConditions
    _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
      selectedConditionalFormalClosureConditions
    hDedekind

/-- The exact Soft A-Tier Universal-RH-plus conditional closure. -/
theorem SOFT_A_TIER_UNIVERSAL_RH_PLUS_CLOSURE :
    DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily →
      UNIVERSAL_RH_PLUS
        _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
          selectedUniversalFamily :=
  _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
    POTENTIALLY_A_TIERABLE_CONDITIONAL_FORMAL_CLOSURE

/-- The same premise reaches both RH-plus target nodes. -/
theorem SOFT_A_TIER_THREE_NODE_FORWARD_CLOSURE :
    DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily →
      UNIVERSAL_RH_PLUS
          _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
            selectedUniversalFamily ∧
      GRAND_RH_PLUS
          _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
            selectedLanglandsFamily :=
  _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
    POTENTIALLY_A_TIERABLE_FULL_THREE_NODE_CLOSURE

/--
The formal-property capstone used for further investigation.  It does not erase
its Dedekind-RH premise and it does not claim unconditional proof.
-/
theorem SOFT_A_TIER_FORMAL_PROPERTY_CLOSURE :
    DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily →
      UNIVERSAL_RH_PLUS
          _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
            selectedUniversalFamily ∧
      UniversalCayleyZeroLoss
          cayleyIdentities
          _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
            selectedUniversalFamily ∧
      GRAND_RH_PLUS
          _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
            selectedLanglandsFamily ∧
      FamilyAllSlopeQQRH
          _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
            selectedLanglandsFamily ∧
      FamilyCofinalSlopeQQRH
          _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
            selectedLanglandsFamily ∧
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
            selectedLanglandsFamily := by
  intro hDedekind
  let P : SelectedFormalProperties := selectedFormalProperties hDedekind
  exact ⟨P.universalRHPlus, P.universalCayleyZeroLoss,
    P.grand.grandRHPlus, P.grand.allSlopeQQRH,
    P.grand.cofinalSlopeQQRH, P.grand.cayleyZeroLoss,
    P.grand.cayleySaturation,
    P.grand.cayleyUnitEnergyPreservation⟩

/--
Optional stronger investigation atlas.  This uses the separately visible
reverse-equivalence extension but still asserts only equivalences, not the
unconditional truth of any RH node.
-/
theorem SOFT_A_TIER_THREE_NODE_EQUIVALENCE_ATLAS :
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
  _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
    POTENTIALLY_A_TIERABLE_THREE_NODE_EQUIVALENCE

/-- The complete Cayley-normal equivalence atlas for replacement work. -/
theorem SOFT_A_TIER_CAYLEY_EQUIVALENCE_ATLAS :
    (UNIVERSAL_RH_PLUS
        _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
          selectedUniversalFamily ↔
      UniversalCayleyZeroLoss
        cayleyIdentities
        _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
          selectedUniversalFamily) ∧
    (UniversalCayleyZeroLoss
        cayleyIdentities
        _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
          selectedUniversalFamily ↔
      FamilyCayleyZeroLoss
        cayleyIdentities
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedLanglandsFamily) ∧
    (FamilyCayleyZeroLoss
        cayleyIdentities
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedLanglandsFamily ↔
      GRAND_RH_PLUS
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedLanglandsFamily) ∧
    (GRAND_RH_PLUS
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedLanglandsFamily ↔
      DedekindCayleyZeroLoss
        cayleyIdentities
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) ∧
    (DedekindCayleyZeroLoss
        cayleyIdentities
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily ↔
      DEDEKIND_RH
        _root_.LanglandsAssembly.PotentiallyATierableGrandRHClosure.
          selectedDedekindFamily) :=
  UniversalGrandDedekindFullEquivalenceChain.adjacentComponents
    _root_.LanglandsAssembly.PotentiallyATierableUniversalClosure.
      POTENTIALLY_A_TIERABLE_FULL_EQUIVALENCE_CHAIN

end SoftATierUniversalClosure
end LanglandsAssembly
