import LanglandsAssembly.GrandRHEquivalences
import LanglandsAssembly.PotentiallyATierableGrandRHClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierGrandRHClosure

open ATierGrandRHStructural
open PotentiallyATierableGrandRHClosure

/-!
# Soft A-Tier GrandRH-plus formal closure

This layer packages the formal properties obtained from the potentially
A-Tierable positive Dedekind bridge.  Dedekind RH remains an explicit theorem
premise.  Neither `GRAND_RH_PLUS` nor any of its family consequences is stored
in the bridge conditions.

The selected closure depends on the copied A-Tierable Cayley structural package
and the visible `potentiallyATierableConditions` bridge package.  It does not
use the separate `grandRHPlusPackage` target axiom or the registered
Dedekind-RH endpoint inhabitant.
-/

/-- The family-level formal properties exported once GrandRH-plus is available. -/
structure FormalProperties
    (A : IdentityPackage) (F : LanglandsFamily) where
  grandRHPlus : GRAND_RH_PLUS F
  allSlopeQQRH : FamilyAllSlopeQQRH F
  cofinalSlopeQQRH : FamilyCofinalSlopeQQRH F
  cayleyZeroLoss : FamilyCayleyZeroLoss A F
  cayleySaturation : FamilyCayleySaturation A F
  cayleyUnitEnergyPreservation :
    FamilyCayleyUnitEnergyPreservation A F

/-- GrandRH-plus canonically supplies the complete structural consequence bundle. -/
def formalPropertiesOfGrandRHPlus
    (A : IdentityPackage) {F : LanglandsFamily}
    (hGrand : GRAND_RH_PLUS F) :
    FormalProperties A F where
  grandRHPlus := hGrand
  allSlopeQQRH :=
    (GRAND_RH_PLUS_iff_familyAllSlopeQQRH A F).mp hGrand
  cofinalSlopeQQRH :=
    (GRAND_RH_PLUS_iff_familyCofinalSlopeQQRH A F).mp hGrand
  cayleyZeroLoss :=
    (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).mp hGrand
  cayleySaturation :=
    (GRAND_RH_PLUS_iff_familyCayleySaturation A F).mp hGrand
  cayleyUnitEnergyPreservation :=
    (GRAND_RH_PLUS_iff_familyCayleyUnitEnergyPreservation A F).mp hGrand

/--
The generic Soft-A constructor: positive Dedekind transfer plus a Dedekind-RH
argument yields every registered structural property of the target family.
-/
def formalPropertiesOfConditions
    {A : IdentityPackage}
    (C : ConditionalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    FormalProperties A C.langlandsFamily :=
  formalPropertiesOfGrandRHPlus A
    (DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_CONDITIONS C hDedekind)

/-- Formal consequence bundle for the selected potentially A-Tierable conditions. -/
abbrev SelectedFormalProperties :=
  FormalProperties cayleyIdentities selectedLanglandsFamily

/-- Selected consequence object, still parametrized by a Dedekind-RH proof. -/
def selectedFormalProperties
    (hDedekind : DEDEKIND_RH selectedDedekindFamily) :
    SelectedFormalProperties :=
  formalPropertiesOfConditions potentiallyATierableConditions hDedekind

/-- The primary Soft-A conditional endpoint. -/
theorem SOFT_A_TIER_GRAND_RH_PLUS_CLOSURE :
    DEDEKIND_RH selectedDedekindFamily →
      GRAND_RH_PLUS selectedLanglandsFamily :=
  POTENTIALLY_A_TIERABLE_SOFT_A_CLOSURE

/--
One proposition-level capstone exposing all formal investigation properties at
once.  Dedekind RH is the only proposition premise.
-/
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
